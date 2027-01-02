#!/usr/bin/env python3
"""Golden Hour Coach — a personal agent living on a Fly Sprite.

Every day it scores the sunset from layered-cloud data, gives the compass
direction to face and a bike-reachable viewing spot, checks air quality,
teaches one F1 English commentary phrase for the ride, and saves the daily
journal to Box through a Sprites connector — so the Sprite never holds the
Box token. Configure your own coordinates via HOME_LAT / HOME_LON /
HOME_TZ / HOME_TZ_OFFSET environment variables. Stdlib only.
"""
import base64, gzip, hashlib, json, math, os, re, threading, time, urllib.request, urllib.parse, urllib.error
from xml.sax.saxutils import escape as xml_escape
from datetime import datetime, timezone, timedelta, date
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
try:
    from zoneinfo import ZoneInfo
except Exception:  # pragma: no cover
    ZoneInfo = None

LAT = float(os.environ.get("HOME_LAT", "0"))
LON = float(os.environ.get("HOME_LON", "0"))
TZ_NAME = os.environ.get("HOME_TZ", "UTC")
TZ = timezone(timedelta(hours=float(os.environ.get("HOME_TZ_OFFSET", "0"))))
BASE = os.path.dirname(os.path.abspath(__file__))
JOURNAL = os.path.join(BASE, "journal.jsonl")
LAST_GOOD = os.path.join(BASE, "last-good-forecast.json")

SPOTS = [  # generic examples; configure your own spots (name, ride minutes)
    ("Lakeside east shore", "湖东岸", 30),
    ("Riverside park lawn", "河边公园草坪", 20),
    ("Wetland boardwalk", "湿地栈道", 30),
    ("Hilltop viewing deck", "山顶观景台", 40),
]

# en, zh, key phrase note, pronunciation, example
PHRASES = [
    ("It's lights out and away we go!", "灯灭，比赛开始！", "lights out = the start signal", "/laɪts aʊt/", "Lights out, and the crowd goes wild."),
    ("He told his father a white lie.", "他对父亲说了一个善意的谎言。", "white lie = a harmless lie", "/waɪt laɪ/", "I told a white lie to spare her feelings."),
    ("Mission accomplished, destiny fulfilled.", "任务达成，宿命圆满。", "destiny fulfilled = fate completed", "/ˈdestɪni fʊlˈfɪld/", "After ten years, destiny fulfilled."),
    ("The grandstands now rise for him.", "看台现在为他而起立。", "rise for him = stand to honour him", "/ˈɡrændstændz/", "The grandstands rise for the winner."),
    ("What a gift that was to give.", "那真是一份了不起的礼物。", "what a gift = a remarkable present", "/ɡɪft/", "What a gift that was to give."),
    ("He's done it! Against all odds!", "他做到了！克服了重重困难！", "against all odds = despite everything", "/əˈɡenst ɔːl ɒdz/", "Against all odds, she won."),
    ("Wheel to wheel through the final corner!", "最后一个弯道并驾齐驱！", "wheel to wheel = side by side racing", "/wiːl tə wiːl/", "They went wheel to wheel into turn one."),
    ("That was a masterclass in defensive driving.", "那是防守驾驶的大师课。", "masterclass = a perfect demonstration", "/ˈmɑːstəklɑːs/", "His race was a masterclass."),
    ("The gap is closing, lap after lap.", "差距一圈一圈地缩小。", "the gap is closing = getting closer", "/ɡæp/", "The gap is closing fast."),
    ("He kept his cool under pressure.", "他在压力下保持了冷静。", "keep your cool = stay calm", "/kiːp jɔː kuːl/", "Keep your cool and finish the job."),
    ("A dream start for the home hero.", "主场英雄的梦幻开局。", "dream start = perfect beginning", "/driːm stɑːt/", "It was a dream start to the season."),
    ("He's flying now, fastest lap of the race!", "他现在飞起来了，全场最快圈！", "flying = going extremely fast", "/ˈflaɪɪŋ/", "She's flying on the last lap."),
    ("The crowd is on its feet!", "全场观众都站起来了！", "on its feet = standing and cheering", "/ɒn ɪts fiːt/", "The crowd is on its feet."),
    ("History is made here today.", "今天在这里创造了历史。", "history is made = a historic moment", "/ˈhɪstri ɪz meɪd/", "History is made here today."),
]

_caches = {}  # (lat, lon, tz_name) -> {"at": ts, "data": (weather, aqi)}
_inflight = {}  # key -> {"event", "result", "error"} single-flight fetches
_fetch_starts = []  # timestamps of fresh upstream fetches (budget window)
FETCH_BUDGET_PER_MIN = 30  # new places/min; cached places never count
# Connection budget: the Sprite is tiny, so concurrent request handling
# is capped — a burst (or a pile of slow clients) queues briefly, then
# gets an honest 503 instead of spawning unbounded threads and eating
# the memory the daily agent needs. /health bypasses the cap so the
# agent's own liveness check can never be starved by visitor traffic.
MAX_CONCURRENT_REQUESTS = 32
_request_slots = threading.BoundedSemaphore(MAX_CONCURRENT_REQUESTS)
_active_requests = 0
_STARTED_AT = time.time()
# Request-shape budget: legitimate URLs here are a path plus a few
# short params, and the one POST carries no body at all, so anything
# far beyond that is a scanner or a mistake — refuse it before it
# costs parsing, memory or a journal write.
MAX_URL_LENGTH = 2048
MAX_POST_BODY_BYTES = 4096
# Keep-alive budget: HTTP/1.1 lets one connection carry the page, the
# forecast and the history instead of paying a fresh connection (and,
# through the Sprite proxy, a fresh TLS handshake) for each — but a
# connection is not a lease forever, so it is recycled after this
# many requests and idle ones still die on the handler timeout.
MAX_REQUESTS_PER_CONNECTION = 100

class UpstreamBusy(Exception):
    """Fresh-fetch budget exhausted; retry_after seconds until a slot."""
    def __init__(self, retry_after):
        super().__init__("too many new places right now — try again shortly")
        self.retry_after = max(1, int(retry_after) + 1)
_lock = threading.Lock()
_journal_lock = threading.Lock()  # serialises journal appends + Box uploads
_TZ_RE = re.compile(r"^[A-Za-z][A-Za-z0-9_+\-]*(/[A-Za-z0-9_+\-]+)*$")

def _get(url, timeout=20):
    with urllib.request.urlopen(url, timeout=timeout) as r:
        return json.load(r)

def _get_text(url, timeout=8):
    req = urllib.request.Request(url, headers={"User-Agent": "golden-hour-coach"})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read().decode(errors="replace")

def tzinfo_for(tz_name, tz_offset=None):
    """IANA zone if available (correct DST offsets), else a fixed offset."""
    if ZoneInfo is not None and tz_name:
        try:
            return ZoneInfo(tz_name)
        except Exception:
            pass
    if tz_offset is not None:
        return timezone(timedelta(hours=tz_offset))
    return TZ

def _home_key():
    return (round(LAT, 2), round(LON, 2), TZ_NAME)

def _persist_last_good(key, data, at):
    """Keep the home place's last good forecast on disk.

    The in-memory stale-while-error cache dies with the process, and a
    Sprite that slept, woke and then met an upstream outage (429, DNS,
    a slow model) used to serve an empty "sky unreachable" page even
    though it had a perfectly good forecast an hour earlier. Only the
    agent's own home place is persisted — visitor coordinates are
    never written anywhere, as promised. Best-effort: a failed write
    must never fail the request that earned the data."""
    if key != _home_key():
        return
    try:
        tmp = LAST_GOOD + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump({"at": at, "weather": data[0], "aqi": data[1]}, f)
        os.replace(tmp, LAST_GOOD)
    except Exception:
        pass

def _load_last_good():
    """Seed the cache from disk at startup, same-day forecasts only.

    assess() treats forecast day 0 as today, so a file from a previous
    day would mislabel yesterday's sky as tonight's — those are
    discarded, never served. A same-day file becomes a normal stale
    entry: fresh enough (<60 min) serves instantly, older triggers a
    refresh and only shows if that refresh fails, with its real age
    reported via data_age_minutes."""
    try:
        with open(LAST_GOOD, encoding="utf-8") as f:
            saved = json.load(f)
        weather, aqi, at = saved["weather"], saved["aqi"], float(saved["at"])
        first_day = weather["daily"]["sunset"][0][:10]
        today = datetime.now(tzinfo_for(TZ_NAME)).date().isoformat()
        if first_day != today or not isinstance(aqi, dict):
            return
        _caches[_home_key()] = {"at": at, "data": (weather, aqi)}
    except Exception:
        pass

_load_last_good()

def fetch_all(lat=LAT, lon=LON, tz_name=TZ_NAME):
    """Weather + AQI for a place, cached 60 min per rounded location.

    Visitor coordinates are only used for this lookup and the in-memory
    cache key (rounded to ~1 km); they are never written to the journal.
    """
    key = (round(lat, 2), round(lon, 2), tz_name)
    # Single-flight per place: the network fetch runs WITHOUT the global
    # lock, so one slow upstream reply for one visitor's town can no
    # longer stall every other place (or the daily agent) behind it.
    # Concurrent requests for the same place share one fetch; requests
    # that find a stale entry while a refresh is already running get
    # the stale data immediately instead of queueing (its age is
    # reported honestly via data_age_minutes).
    with _lock:
        entry = _caches.get(key)
        if entry and time.time() - entry["at"] < 3600:
            return entry["data"] + (entry["at"],)
        flight = _inflight.get(key)
        if flight is None:
            flight = {"event": threading.Event(), "result": None,
                      "error": None}
            _inflight[key] = flight
            leader = True
        else:
            leader = False
    if not leader:
        if entry:  # stale-while-revalidate: don't queue behind refresh
            return entry["data"] + (entry["at"],)
        flight["event"].wait()
        if flight["result"] is not None:
            return flight["result"]
        raise flight["error"]
    # Upstream budget: anyone can ask for any coordinates, so without a
    # cap a script cycling through towns could burn the free forecast
    # quota (and the Sprite's bandwidth) in minutes. Fresh fetches for
    # new places are budgeted per minute; cached places, stale data and
    # the agent's own home place (one key, cached hourly) never count,
    # so the daily journal can never be starved by visitor traffic.
    home_key = (round(LAT, 2), round(LON, 2), TZ_NAME)
    with _lock:
        now_ts = time.time()
        _fetch_starts[:] = [t for t in _fetch_starts if now_ts - t < 60]
        busy_for = None
        if key != home_key:
            if len(_fetch_starts) >= FETCH_BUDGET_PER_MIN:
                busy_for = 60 - (now_ts - _fetch_starts[0])
            else:
                _fetch_starts.append(now_ts)
    if busy_for is not None:
        err = UpstreamBusy(busy_for)
        with _lock:
            _inflight.pop(key, None)
            if entry:  # stale beats an error for a place we know
                flight["result"] = entry["data"] + (entry["at"],)
            else:
                flight["error"] = err
            flight["event"].set()
        if entry:
            return flight["result"]
        raise err
    try:
        data = _fetch_fresh(key[0], key[1], tz_name)
    except Exception as e:
        with _lock:
            _inflight.pop(key, None)
            if entry:  # stale-while-error: keep serving last good data
                flight["result"] = entry["data"] + (entry["at"],)
            else:
                flight["error"] = e
            flight["event"].set()
        if entry:
            return flight["result"]
        raise
    with _lock:
        if len(_caches) >= 24 and key not in _caches:
            # bound memory: drop the oldest entry
            _caches.pop(min(_caches, key=lambda k: _caches[k]["at"]), None)
        _caches[key] = {"at": time.time(), "data": data}
        flight["result"] = data + (_caches[key]["at"],)
        _inflight.pop(key, None)
        flight["event"].set()
    _persist_last_good(key, data, flight["result"][2])
    return flight["result"]

def _fetch_fresh(lat, lon, tz_name):
        for attempt in range(2):
            try:
                return _fetch_once(lat, lon, tz_name)
            except urllib.error.HTTPError as e:
                if e.code == 429 or attempt:  # rate-limited: back off, don't retry
                    raise
                time.sleep(2)
            except Exception:
                if attempt:
                    raise
                time.sleep(2)

def _fetch_once(lat, lon, tz_name):
    q = urllib.parse.urlencode({
        "latitude": lat, "longitude": lon, "timezone": tz_name,
        "hourly": "cloud_cover_low,cloud_cover_mid,cloud_cover_high,visibility,"
                  "precipitation_probability,rain,showers,temperature_2m,apparent_temperature,"
                  "dew_point_2m,relative_humidity_2m,wind_speed_10m,"
                  "wind_direction_10m,wind_gusts_10m,weather_code,snowfall,snow_depth,"
                  "pressure_msl,uv_index,uv_index_clear_sky,"
                  "wind_speed_850hPa,wind_direction_850hPa,"
                  "wind_speed_500hPa,wind_direction_500hPa",
        "daily": "sunset,sunrise", "forecast_days": 7})
    w = _get(f"https://api.open-meteo.com/v1/forecast?{q}")
    aqi = {}
    try:
        q2 = urllib.parse.urlencode({
            "latitude": lat, "longitude": lon, "timezone": tz_name,
            "hourly": "us_aqi,pm2_5", "forecast_days": 7})
        a = _get(f"https://air-quality-api.open-meteo.com/v1/air-quality?{q2}")
        aqi = {t: (a["hourly"]["us_aqi"][i], a["hourly"]["pm2_5"][i])
               for i, t in enumerate(a["hourly"]["time"])}
    except Exception:
        pass
    # Aerosol loading (smoke/dust haze): optional by design, fetched
    # separately so a failure here can never take the AQI down with it.
    try:
        q4 = urllib.parse.urlencode({
            "latitude": lat, "longitude": lon, "timezone": tz_name,
            "hourly": "aerosol_optical_depth,dust,pm10",
            "forecast_days": 7})
        ae = _get(f"https://air-quality-api.open-meteo.com/v1/air-quality?{q4}",
                  timeout=8)
        ah = ae.get("hourly") or {}
        if ah.get("time"):
            w["_aerosol"] = {
                t: [ah["aerosol_optical_depth"][i], ah["dust"][i],
                    ah["pm10"][i]]
                for i, t in enumerate(ah["time"])}
    except Exception:
        pass
    # Second opinion: two independent weather models (DWD ICON, NOAA GFS)
    # re-score the same sunset from their own cloud layers, so a GO call
    # is never one model's fluke. Optional by design — if this fetch
    # fails, the main forecast still stands and the page says so.
    try:
        q3 = urllib.parse.urlencode({
            "latitude": lat, "longitude": lon, "timezone": tz_name,
            "hourly": "cloud_cover_low,cloud_cover_mid,cloud_cover_high",
            "forecast_days": 7, "models": "icon_seamless,gfs_seamless"})
        m = _get(f"https://api.open-meteo.com/v1/forecast?{q3}")
        mh = m.get("hourly") or {}
        models = {}
        for model, label in (("icon_seamless", "ICON"), ("gfs_seamless", "GFS")):
            series = {}
            for var in ("cloud_cover_low", "cloud_cover_mid",
                        "cloud_cover_high"):
                # Multi-model responses suffix each variable with the
                # model name; tolerate an unsuffixed series too.
                series[var] = mh.get(f"{var}_{model}") or mh.get(var)
            if all(series.values()) and mh.get("time"):
                models[label] = {"time": mh["time"], **series}
        if models:
            w["_models"] = models
    except Exception:
        pass
    # Space weather: NOAA SWPC planetary Kp forecast (3-hour blocks,
    # ~3 days). Optional by design — aurora watch reports 'unknown'
    # without it, never an assumed quiet sky. Short timeout so a slow
    # space-weather feed can never hold up the sunset forecast.
    try:
        rows = _get("https://services.swpc.noaa.gov/products/"
                    "noaa-planetary-k-index-forecast.json", timeout=8)
        kp = []
        for row in rows or []:
            if isinstance(row, dict):
                t, v = row.get("time_tag"), row.get("kp", row.get("Kp"))
            elif isinstance(row, (list, tuple)) and len(row) >= 2:
                t, v = row[0], row[1]
            else:
                continue
            try:
                kp.append([str(t), float(v)])
            except (TypeError, ValueError):
                continue  # header row / NaN bins are skipped, not zeroed
        if kp:
            w["_kp"] = kp
    except Exception:
        pass
    # ISS orbital elements (CelesTrak TLE, public). Optional by design —
    # iss_watch reports 'unknown' without them, never a guessed pass.
    # Short timeout so it can never hold up the sunset forecast.
    try:
        tle = [ln.strip() for ln in _get_text(
            "https://celestrak.org/NORAD/elements/gp.php"
            "?CATNR=25544&FORMAT=TLE").splitlines() if ln.strip()]
        lines = [ln for ln in tle if ln[0] in "12" and len(ln) > 60]
        if len(lines) >= 2:
            w["_iss_tle"] = lines[:2]
    except Exception:
        pass
    return (w, aqi)

def sunset_azimuth(d, lat=LAT):
    decl = math.radians(-23.44 * math.cos(math.radians(360 / 365 * (d.timetuple().tm_yday + 10))))
    cos_az = math.sin(decl) / max(0.2, math.cos(math.radians(lat)))
    return round(360 - math.degrees(math.acos(max(-1, min(1, cos_az)))))

def sunrise_azimuth(d, lat=LAT):
    """Mirror of sunset_azimuth: where the sun comes up, for dawn patrol."""
    return (360 - sunset_azimuth(d, lat)) % 360

def twilight_times(d, lat, sunset_dt):
    """Golden/blue-hour and twilight phase times from solar geometry.

    Anchored on the forecast sunset (sun at -0.833°), each phase is the
    moment the sun reaches a standard altitude: golden hour starts at
    +6°, civil dusk (blue hour ends) at -6°, nautical dusk at -12° and
    astronomical dusk at -18°. The hour-angle difference from sunset,
    at 15°/hour, gives the offset — no extra API call, and a phase the
    sun never reaches (high-latitude summer) is reported as None
    instead of a made-up time."""
    decl = math.radians(-23.44 * math.cos(math.radians(360 / 365 * (d.timetuple().tm_yday + 10))))
    phi = math.radians(max(-89.0, min(89.0, lat)))
    def hour_angle(alt_deg):
        cos_h = ((math.sin(math.radians(alt_deg)) - math.sin(phi) * math.sin(decl))
                 / max(1e-6, math.cos(phi) * math.cos(decl)))
        if cos_h < -1 or cos_h > 1:
            return None
        return math.degrees(math.acos(cos_h))
    base = hour_angle(-0.833)
    phases = []
    for key, label, icon, alt in (
            ("golden_start", "Golden hour starts", "✨", 6.0),
            ("sunset", "Sunset", "☀️", -0.833),
            ("civil_dusk", "Blue hour ends (civil dusk)", "🔵", -6.0),
            ("nautical_dusk", "Nautical dusk", "⚓", -12.0),
            ("astronomical_dusk", "Astronomical dusk — true night", "🌌", -18.0)):
        h = hour_angle(alt)
        if h is None or base is None:
            phases.append({"key": key, "label": label, "icon": icon,
                           "time": None, "minutes_from_sunset": None})
        else:
            mins = round((h - base) / 15 * 60)
            phases.append({"key": key, "label": label, "icon": icon,
                           "time": f"{sunset_dt + timedelta(minutes=mins):%H:%M}",
                           "minutes_from_sunset": mins})
    civil = next(p for p in phases if p["key"] == "civil_dusk")
    return {"phases": phases,
            "blue_hour_minutes": civil["minutes_from_sunset"],
            "note": ("Computed from solar geometry for this latitude and date; "
                     "a missing phase means the sun never sinks that far tonight.")}

def moon_tonight(sunset_dt, lat, low, mid, visibility_km, twilight):
    """Tonight's moon from the synodic cycle alone — no extra API call.

    Age is counted from the known new moon of 2000-01-06 18:14 UTC;
    illumination follows (1-cos)/2 over the 29.53-day cycle. Combined
    with the forecast cloud and whether true night (astronomical dusk)
    arrives, the agent says whether staying out after the afterglow is
    for moonlight, for stars, or for neither. Phase emoji mirror for
    the southern hemisphere, where the lit limb appears on the other side."""
    synodic = 29.53058867
    known_new = datetime(2000, 1, 6, 18, 14, tzinfo=timezone.utc)
    age = ((sunset_dt.astimezone(timezone.utc) - known_new).total_seconds()
           / 86400) % synodic
    illum = round(100 * (1 - math.cos(2 * math.pi * age / synodic)) / 2)
    names = ["New moon", "Waxing crescent", "First quarter", "Waxing gibbous",
             "Full moon", "Waning gibbous", "Last quarter", "Waning crescent"]
    icons = ["🌑", "🌒", "🌓", "🌔", "🌕", "🌖", "🌗", "🌘"]
    sector = int((age / synodic * 8) + 0.5) % 8
    icon = icons[sector]
    if lat < 0:  # southern hemisphere sees the mirror image
        icon = {"🌒": "🌘", "🌓": "🌗", "🌔": "🌖",
                "🌖": "🌔", "🌗": "🌓", "🌘": "🌒"}.get(icon, icon)
    to_full = 0 if illum >= 98 else round((synodic / 2 - age) % synodic)
    to_new = 0 if illum <= 2 else round((synodic - age) % synodic)
    cloud = max(low, mid)
    true_night = any(p["key"] == "astronomical_dusk" and p["time"]
                     for p in twilight["phases"])
    if cloud >= 70:
        verdict = "cloud will likely hide the moon and stars alike"
    elif illum >= 85:
        verdict = "bright moonlight for the ride home — stars will wash out"
    elif illum <= 15 and true_night and visibility_km >= 10:
        verdict = "dark skies after true night — stay for the stars"
    elif illum <= 15:
        verdict = "a dark moon, but haze or lingering twilight limits stargazing"
    else:
        verdict = "moonlight and the brighter stars share the sky"
    return {"phase": names[sector], "icon": icon, "illumination_pct": illum,
            "age_days": round(age, 1),
            "days_to_full": to_full, "days_to_new": to_new,
            "verdict": verdict,
            "note": "Computed from the 29.53-day lunar cycle; no extra API call."}

def _moon_altaz(dt_utc, lat, lon):
    """Moon altitude/azimuth (degrees) at a UTC instant, low precision.

    Simplified lunar theory (mean longitude + the main periodic term,
    ecliptic latitude from the argument of latitude) is good to a few
    tenths of a degree — plenty for a rise time to the nearest few
    minutes and a compass bearing. No extra API call."""
    jd = dt_utc.timestamp() / 86400 + 2440587.5
    t = (jd - 2451545.0) / 36525
    l_prime = (218.3164477 + 481267.88123421 * t) % 360
    m_prime = math.radians((134.9633964 + 477198.8675055 * t) % 360)
    f_arg = math.radians((93.2720950 + 483202.0175233 * t) % 360)
    ecl_lon = math.radians(l_prime + 6.289 * math.sin(m_prime))
    ecl_lat = math.radians(5.128 * math.sin(f_arg))
    eps = math.radians(23.4392911)
    ra = math.atan2(math.sin(ecl_lon) * math.cos(eps)
                    - math.tan(ecl_lat) * math.sin(eps),
                    math.cos(ecl_lon))
    dec = math.asin(max(-1, min(1, math.sin(ecl_lat) * math.cos(eps)
                                + math.cos(ecl_lat) * math.sin(eps)
                                * math.sin(ecl_lon))))
    gmst = (280.46061837 + 360.98564736629 * (jd - 2451545.0)) % 360
    hour = math.radians((gmst + lon - math.degrees(ra)) % 360)
    phi = math.radians(lat)
    alt = math.asin(max(-1, min(1, math.sin(dec) * math.sin(phi)
                                + math.cos(dec) * math.cos(phi)
                                * math.cos(hour))))
    az = math.atan2(math.sin(hour),
                    math.cos(hour) * math.sin(phi)
                    - math.tan(dec) * math.cos(phi))
    return math.degrees(alt), (math.degrees(az) + 180) % 360


def moonrise_watch(sunset_dt, lat, lon, az, low, mid, moon, score,
                   storm_veto=False):
    """The second golden hour: a near-full moon rising as the sun sets.

    Phase alone never said when the moon appears. A full moon rises
    opposite the setting sun, so the best evenings of the month are
    double features — fire cloud one way, a huge amber moon the other
    — and they are missed by everyone who only faces west. The agent
    scans the moon's altitude across the evening (simplified lunar
    theory, no extra API call), finds the moonrise nearest sunset and
    its compass bearing, and judges the pairing against illumination
    and forecast cloud. Moonrise is the upper limb on the horizon:
    centre altitude ≈ +0.125° once refraction, semidiameter and
    parallax are netted. A moon already up at sunset is reported as
    the ride-home light it is; a thin or late moon says so plainly.
    The thunderstorm veto still wins."""
    horizon = 0.125
    start = sunset_dt - timedelta(hours=14)
    steps = int(30 * 60 / 5)  # 5-minute scan, sunset-14h .. sunset+16h
    samples = []
    for k in range(steps + 1):
        dt = start + timedelta(minutes=5 * k)
        alt, maz = _moon_altaz(dt.astimezone(timezone.utc), lat, lon)
        samples.append((dt, alt, maz))
    events = []  # (kind, dt, azimuth) refined by bisection
    for (dt0, alt0, _), (dt1, alt1, _) in zip(samples, samples[1:]):
        if (alt0 - horizon) * (alt1 - horizon) >= 0:
            continue
        lo_t, hi_t = dt0, dt1
        for _ in range(24):
            mid_t = lo_t + (hi_t - lo_t) / 2
            alt_m, _ = _moon_altaz(mid_t.astimezone(timezone.utc), lat, lon)
            if (alt_m - horizon) * (alt0 - horizon) <= 0:
                hi_t = mid_t
            else:
                lo_t = mid_t
        when = lo_t + (hi_t - lo_t) / 2
        _, maz = _moon_altaz(when.astimezone(timezone.utc), lat, lon)
        events.append(("rise" if alt1 > alt0 else "set", when, maz))
    rises = [e for e in events if e[0] == "rise"]
    sets = [e for e in events if e[0] == "set"]
    rise = min(rises, key=lambda e: abs((e[1] - sunset_dt).total_seconds()),
               default=None)
    moonset = min(sets, key=lambda e: abs((e[1] - sunset_dt).total_seconds()),
                  default=None)
    alt_sunset, az_sunset = _moon_altaz(
        sunset_dt.astimezone(timezone.utc), lat, lon)
    illum = moon["illumination_pct"]
    cloud = max(low, mid)
    rise_min = (round((rise[1] - sunset_dt).total_seconds() / 60)
                if rise else None)
    antisolar = (az + 180) % 360
    offset = (abs((rise[2] - antisolar + 180) % 360 - 180)
              if rise else None)
    if rise and -30 <= rise_min <= 60 and illum >= 60 and cloud < 75:
        level = "golden"
    elif rise and -90 <= rise_min <= 120 and illum >= 40 and cloud < 85:
        level = "possible"
    elif alt_sunset >= 5 and illum >= 30:
        level = "evening"
    elif rise and 60 < rise_min <= 360 and illum >= 40:
        level = "late"
    else:
        level = "quiet"
    def fmt(e):
        return f"{e[1]:%H:%M}" if e else None
    def bearing(e):
        return round(e[2]) % 360 if e else None
    rise_day = (" (next day)" if rise and rise[1].date() > sunset_dt.date()
                else " (previous day)" if rise
                and rise[1].date() < sunset_dt.date() else "")
    rise_txt = (f"moonrise {fmt(rise)}{rise_day} facing {bearing(rise)}° "
                f"{COMPASS8[round(rise[2] / 45) % 8]}"
                if rise else "no moonrise near tonight")
    when_txt = ("at sunset" if rise_min == 0 else
                f"{abs(rise_min)} min {'after' if rise_min > 0 else 'before'} sunset"
                if rise_min is not None else "")
    if storm_veto and level in ("golden", "possible"):
        headline = (f"🌕 A {illum}%-lit {rise_txt} ({when_txt}) would "
                    f"pair with the sunset — but the thunderstorm veto "
                    f"wins; watch it from indoors if the sky clears.")
    elif level == "golden":
        headline = (f"🌕 Double golden hour: {rise_txt}, {when_txt} — "
                    f"a {illum}%-lit moon climbing opposite the sunset "
                    f"while the afterglow burns. Face both ways tonight.")
    elif level == "possible":
        headline = (f"🌕 Moonrise worth planning around: {rise_txt}, "
                    f"{when_txt}, {illum}% lit — turn around after the "
                    f"afterglow peaks.")
    elif level == "evening":
        headline = (f"🌕 The {illum}%-lit moon is already "
                    f"{round(alt_sunset)}° up at sunset facing "
                    f"{round(az_sunset) % 360}° "
                    f"{COMPASS8[round(az_sunset / 45) % 8]} — moonlight "
                    f"for the ride home.")
    elif level == "late":
        headline = (f"🌕 {rise_txt.capitalize()}, {when_txt} "
                    f"({illum}% lit) — too late to pair with the "
                    f"afterglow, a bonus only if you stay out.")
    elif illum < 25:
        headline = (f"🌑 A thin {illum}%-lit moon tonight — no moonrise "
                    f"show to plan around ({rise_txt}).")
    else:
        headline = (f"🌕 No moonrise pairing tonight: {rise_txt}"
                    + (f", {when_txt}" if when_txt else "")
                    + f", {illum}% lit — the sunset keeps the stage.")
    facts = (f"{moon['phase']}, {illum}% lit; moon "
             f"{round(alt_sunset)}° up at sunset"
             + (f"; {rise_txt} ({when_txt}, "
                f"{round(offset)}° off the antisolar point)"
                if rise else "")
             + (f"; moonset {fmt(moonset)}" if moonset else "")
             + f"; low/mid cloud {low}%/{mid}%")
    if cloud >= 75 and level in ("golden", "possible"):
        facts += " — cloud may swallow the moon's first minutes"
    actions = []
    if level in ("golden", "possible") and not storm_veto:
        actions = [
            {"icon": "🧭", "text": (
                f"Pick a spot with both horizons: sunset {round(az) % 360}° "
                f"{COMPASS8[round(az / 45) % 8]} one way, moonrise "
                f"{bearing(rise)}° {COMPASS8[round(rise[2] / 45) % 8]} "
                f"the other — a lakeshore or ridge beats a west-only wall.")},
            {"icon": "📷", "text": (
                "The moon looks largest in its first 15 minutes, amber "
                "and huge against foreground silhouettes: longest lens "
                "you have, expose for the moon's surface, not the sky, "
                "or it blows out to a white disc.")},
            {"icon": "🔁", "text": (
                "Shoot the afterglow first, then turn: the moon only "
                "gets higher and smaller-looking, while the colour "
                "behind you is gone in minutes.")}]
    return {"level": level, "moonrise": fmt(rise),
            "moonrise_degrees": bearing(rise),
            "moonrise_compass": (COMPASS8[round(rise[2] / 45) % 8]
                                 if rise else None),
            "minutes_from_sunset": rise_min,
            "moonset": fmt(moonset),
            "altitude_at_sunset_deg": round(alt_sunset),
            "azimuth_at_sunset_deg": round(az_sunset) % 360,
            "antisolar_offset_deg": round(offset) if offset is not None else None,
            "illumination_pct": illum,
            "headline": headline, "detail": f"Why: {facts}.",
            "actions": actions,
            "method": ("simplified lunar theory scanned across the "
                       "evening (rise = upper limb on the horizon, "
                       "centre ≈ +0.125°), judged against illumination "
                       "and forecast cloud; good to a few minutes and "
                       "a compass point, no extra API call")}

# WMM2025 Gauss coefficients (n, m, g, h in nT), truncated at degree 8.
# Source: NOAA/NCEI World Magnetic Model 2025 coefficient file (public
# domain). A centred dipole alone misstates declination by 10°+ in
# places (e.g. western Europe), so the coach carries the real model.
_WMM2025 = (
    (1,0,-29351.8,0.0), (1,1,-1410.8,4545.4), (2,0,-2556.6,0.0), (2,1,2951.1,-3133.6),
    (2,2,1649.3,-815.1), (3,0,1361.0,0.0), (3,1,-2404.1,-56.6), (3,2,1243.8,237.5),
    (3,3,453.6,-549.5), (4,0,895.0,0.0), (4,1,799.5,278.6), (4,2,55.7,-133.9),
    (4,3,-281.1,212.0), (4,4,12.1,-375.6), (5,0,-233.2,0.0), (5,1,368.9,45.4),
    (5,2,187.2,220.2), (5,3,-138.7,-122.9), (5,4,-142.0,43.0), (5,5,20.9,106.1),
    (6,0,64.4,0.0), (6,1,63.8,-18.4), (6,2,76.9,16.8), (6,3,-115.7,48.8),
    (6,4,-40.9,-59.8), (6,5,14.9,10.9), (6,6,-60.7,72.7), (7,0,79.5,0.0),
    (7,1,-77.0,-48.9), (7,2,-8.8,-14.4), (7,3,59.3,-1.0), (7,4,15.8,23.4),
    (7,5,2.5,-7.4), (7,6,-11.1,-25.1), (7,7,14.2,-2.3), (8,0,23.2,0.0),
    (8,1,10.8,7.1), (8,2,-17.5,-12.6), (8,3,2.0,11.4), (8,4,-21.7,-9.7),
    (8,5,16.9,12.7), (8,6,15.0,0.7), (8,7,-16.8,-5.2), (8,8,0.9,3.9),
)


def _schmidt_legendre(lat_deg, nmax=8):
    """Schmidt semi-normalised P_n^m(sin lat) for n <= nmax."""
    x = math.sin(math.radians(lat_deg))
    s_ = math.sqrt(max(0.0, 1 - x * x))
    u = {(0, 0): 1.0}
    for m in range(nmax + 1):
        if m:
            u[(m, m)] = (2 * m - 1) * s_ * u[(m - 1, m - 1)]
        if m < nmax:
            u[(m + 1, m)] = (2 * m + 1) * x * u[(m, m)]
        for n in range(m + 2, nmax + 1):
            u[(n, m)] = ((2 * n - 1) * x * u[(n - 1, m)]
                         - (n + m - 1) * u[(n - 2, m)]) / (n - m)
    return {(n, m): v * (1.0 if m == 0 else math.sqrt(
        2 * math.factorial(n - m) / math.factorial(n + m)))
        for (n, m), v in u.items()}


def compass_declination(lat, lon, az):
    """True north vs the needle: magnetic declination where you stand.

    Every bearing on this page is a true azimuth, but a phone compass
    that is not set to true north reads magnetic north — a few degrees
    off in much of the world, 10-25° off in places like eastern North
    America, South Africa or Siberia, enough to face the wrong gap in
    the skyline. Declination (east positive) comes from the WMM2025
    spherical-harmonic model truncated at degree 8 on a spherical
    Earth, epoch 2025, no extra API call: good to roughly a degree,
    honestly labelled approximate — crustal anomalies and a badly
    calibrated phone can add more. Near the magnetic poles the
    horizontal field fades and a compass stops meaning much, so that
    reports 'unknown' instead of a confident number.
    """
    true_az = round(az) % 360
    true_compass = COMPASS8[round(true_az / 45) % 8]
    method = ("WMM2025 (NOAA/NCEI, public domain) spherical harmonics "
              "truncated at degree 8 on a spherical Earth, epoch 2025; "
              "approximate to ~1°, local anomalies and phone "
              "calibration can add more; no extra API call")
    if abs(lat) > 85:
        return {"level": "unknown", "declination_deg": None,
                "declination_label": None,
                "true_azimuth_deg": true_az, "true_compass": true_compass,
                "magnetic_azimuth_deg": None, "magnetic_compass": None,
                "headline": ("🧭 Too close to the pole for a compass "
                             "correction — face the sun itself, not "
                             "the needle."),
                "detail": ("Why: at this latitude magnetic north "
                           "swings wildly with small moves, so no "
                           "honest single correction exists."),
                "actions": [{"icon": "🧭", "text": (
                    "Use the sun's position or a GPS heading instead "
                    "of a magnetic compass here")}],
                "method": method}
    lam = math.radians(lon)
    eps = 1e-4  # radians of latitude, for dP/dtheta by difference
    d_eps = math.degrees(eps)
    p0 = _schmidt_legendre(lat)
    pp = _schmidt_legendre(lat + d_eps)
    pm = _schmidt_legendre(lat - d_eps)
    sin_theta = math.cos(math.radians(lat))
    north = east = 0.0
    for n, m, g, h in _WMM2025:
        cm, sm = math.cos(m * lam), math.sin(m * lam)
        # dP/dtheta = -dP/d(latitude); X (north) = sum t * dP/dtheta
        north += (g * cm + h * sm) * (-(pp[(n, m)] - pm[(n, m)])
                                      / (2 * eps))
        if m:
            east += (m / sin_theta) * p0[(n, m)] * (g * sm - h * cm)
    horiz = math.hypot(north, east)
    if horiz < 2000:  # nT: needle barely knows which way is north
        return {"level": "unknown", "declination_deg": None,
                "declination_label": None,
                "true_azimuth_deg": true_az, "true_compass": true_compass,
                "magnetic_azimuth_deg": None, "magnetic_compass": None,
                "headline": ("🧭 The horizontal magnetic field is too "
                             "weak here for a compass correction — "
                             "face the sun itself, not the needle."),
                "detail": (f"Why: horizontal field ≈{horiz:.0f} nT; "
                           "near a magnetic pole a compass reading "
                           "is mostly noise and local metal."),
                "actions": [{"icon": "🧭", "text": (
                    "Use the sun's position or a GPS heading instead "
                    "of a magnetic compass here")}],
                "method": method}
    decl = math.degrees(math.atan2(east, north))
    if decl <= -179.95:  # keep the rounded value in (-180, 180]
        decl += 360
    mag_az = round(true_az - decl) % 360
    mag_compass = COMPASS8[round(mag_az / 45) % 8]
    label = f"{abs(decl):.1f}° {'E' if decl >= 0 else 'W'}"
    signed = f"{decl:+.0f}°"
    if abs(decl) < 1:
        level = "negligible"
        headline = (f"🧭 Magnetic north ≈ true north here "
                    f"(declination {label}) — face {true_az}° "
                    f"{true_compass} on any compass setting.")
    else:
        level = "notable" if abs(decl) >= 5 else "mild"
        headline = (f"🧭 Face {true_az}° {true_compass} true — a "
                    f"magnetic compass reads ≈{mag_az}° here "
                    f"(declination {signed}, approx.).")
    detail = ("Why: bearings on this page are true azimuths. If your "
              "phone compass is set to true north, use "
              f"{true_az}°; if it reads magnetic north, the same "
              f"direction shows ≈{mag_az}° here.")
    actions = [{"icon": "🧭", "text": (
        "Check the compass setting first: true-north mode wants "
        f"{true_az}°, magnetic mode ≈{mag_az}°")},
        {"icon": "🚲", "text": (
            "Calibrate away from the bike, car keys and railings — "
            "nearby metal bends the needle more than declination "
            "does")}]
    if level == "notable":
        actions.insert(1, {"icon": "⚠️", "text": (
            f"Following {true_az}° on a magnetic compass here "
            f"points ≈{abs(round(decl))}° off the sunset — the "
            "correction is the difference between the right gap "
            "and the wrong one")})
    return {"level": level, "declination_deg": round(decl, 1),
            "declination_label": label,
            "true_azimuth_deg": true_az, "true_compass": true_compass,
            "magnetic_azimuth_deg": mag_az,
            "magnetic_compass": mag_compass,
            "horizontal_field_nt": round(horiz),
            "headline": headline, "detail": detail,
            "actions": actions, "method": method}



# name, peak (month, day), active days before/after peak, ZHR, radiant,
# favoured hemisphere, activity width (sigma, days), character note.
# Peak dates drift by a day or so year to year — labelled approximate.
METEOR_SHOWERS = [
    ("Quadrantids", (1, 3), 6, 9, 110, "Boötes", "N", 1.2,
     "a sharp peak only hours wide — timing is everything"),
    ("Lyrids", (4, 22), 8, 8, 18, "Lyra", "N", 3.0,
     "modest but reliable, with occasional bright fireballs"),
    ("Eta Aquariids", (5, 6), 17, 22, 50, "Aquarius", "S", 5.0,
     "fast meteors from Halley's comet, best before dawn"),
    ("Delta Aquariids", (7, 30), 18, 24, 25, "Aquarius", "S", 6.0,
     "a steady southern stream through late July"),
    ("Perseids", (8, 12), 26, 12, 100, "Perseus", "N", 4.0,
     "the summer classic — bright, frequent, forgiving"),
    ("Draconids", (10, 8), 2, 2, 10, "Draco", "N", 1.0,
     "usually quiet, occasionally erupts; best in the evening"),
    ("Orionids", (10, 21), 19, 17, 20, "Orion", "both", 5.0,
     "Halley's other gift — fast and fine"),
    ("Leonids", (11, 17), 11, 13, 15, "Leo", "both", 3.0,
     "quiet most years, storms in living memory"),
    ("Geminids", (12, 14), 10, 6, 150, "Gemini", "both", 2.5,
     "the year's richest shower, and it starts in the evening"),
    ("Ursids", (12, 22), 5, 4, 10, "Ursa Minor", "N", 2.0,
     "a small solstice shower for patient northern watchers"),
]

def meteor_watch(h, di, d, lat, twilight, moon, storm_veto=False):
    """After the afterglow: is tonight worth staying out for meteors?

    The sunset plan ends at true night, but some nights the sky keeps
    going. The agent keeps the major-shower calendar, works out where
    tonight sits against the nearest peak (activity falls off with a
    per-shower width — the Quadrantids peak is hours wide, the
    Perseids forgive a week), then discounts the textbook ZHR by what
    actually decides what you see: forecast cloud through the night
    hours (22:00–04:00, layers combined), moonlight washout from the
    lunar cycle, whether this hemisphere gets the radiant, and night
    visibility. The result is an honest visible-per-hour estimate, not
    the brochure number. A storm veto still wins: no meteor is worth
    lightning. No extra API call — the night hours are already in the
    7-day forecast."""
    candidates = []
    for name, (pm, pd), before, after, zhr, radiant, hemi, sigma, note \
            in METEOR_SHOWERS:
        for year in (d.year - 1, d.year, d.year + 1):
            try:
                peak = date(year, pm, pd)
            except ValueError:
                continue
            delta = (peak - d).days  # >0 peak ahead, <0 peak passed
            candidates.append({
                "name": name, "peak": peak, "delta": delta,
                "before": before, "after": after, "zhr": zhr,
                "radiant": radiant, "hemi": hemi, "sigma": sigma,
                "note": note, "active": -after <= delta <= before})
    active = [c for c in candidates if c["active"]]
    # Tonight's shower: the active one nearest its peak; otherwise the
    # next peak on the calendar, so a quiet night still gets a date.
    chosen = (min(active, key=lambda c: abs(c["delta"])) if active else
              min((c for c in candidates if c["delta"] > 0),
                  key=lambda c: c["delta"]))
    # Night cloud: 22:00 today → 04:00 tomorrow from the same forecast.
    times = h.get("time") or []
    night = []
    for j in range(di * 24 + 22, di * 24 + 29):
        if j >= len(times):
            break
        layers = []
        for var in ("cloud_cover_low", "cloud_cover_mid",
                    "cloud_cover_high"):
            series = h.get(var) or []
            layers.append(series[j] if j < len(series)
                          and series[j] is not None else None)
        if any(v is None for v in layers):
            continue
        combined = 100 * (1 - math.prod(1 - v / 100 for v in layers))
        vis_series = h.get("visibility") or []
        night.append({"time": times[j][11:16], "cloud": combined,
                      "visibility_km": (vis_series[j] / 1000
                                        if j < len(vis_series)
                                        and vis_series[j] is not None
                                        else None)})
    night_cloud = (round(sum(n["cloud"] for n in night) / len(night))
                   if night else None)
    clearest = min(night, key=lambda n: n["cloud"]) if night else None
    night_vis = [n["visibility_km"] for n in night
                 if n["visibility_km"] is not None]
    night_vis_km = (round(sum(night_vis) / len(night_vis), 1)
                    if night_vis else None)
    illum = moon["illumination_pct"]
    if chosen["hemi"] == "N":
        radiant_factor = 1.0 if lat >= 10 else 0.65 if lat >= -10 else 0.35
    elif chosen["hemi"] == "S":
        radiant_factor = 1.0 if lat <= 10 else 0.6 if lat <= 35 else 0.4
    else:
        radiant_factor = 0.9
    activity = math.exp(-0.5 * (chosen["delta"] / chosen["sigma"]) ** 2)
    cloud_factor = ((1 - night_cloud / 100) ** 1.2
                    if night_cloud is not None else 0.6)
    moon_factor = 1 - 0.75 * illum / 100
    vis_factor = (max(0.4, min(1.0, night_vis_km / 20 + 0.3))
                  if night_vis_km is not None else 0.8)
    # 0.55: ZHR assumes a perfect dark sky with the radiant overhead;
    # a real observer under real skies sees roughly half of it.
    per_hour = (0.55 * chosen["zhr"] * activity * radiant_factor
                * cloud_factor * moon_factor * vis_factor) \
        if chosen["active"] else 0
    per_hour = round(per_hour)
    astro = next((p["time"] for p in twilight["phases"]
                  if p["key"] == "astronomical_dusk"), None)
    if not chosen["active"]:
        level = "upcoming" if chosen["delta"] <= 10 else "quiet"
    elif per_hour >= 20:
        level = "promising"
    elif per_hour >= 6:
        level = "possible"
    else:
        level = "poor"
    peak_label = chosen["peak"].strftime("%b %-d")
    when = ("tonight" if chosen["delta"] == 0 else
            "tomorrow night" if chosen["delta"] == 1 else
            f"in {chosen['delta']} days" if chosen["delta"] > 1 else
            "last night" if chosen["delta"] == -1 else
            f"{-chosen['delta']} days ago")
    facts = (f"{chosen['name']} peak ≈ {peak_label} ({when}), textbook "
             f"ZHR {chosen['zhr']}/h from {chosen['radiant']}; night "
             f"cloud ≈ {night_cloud}% (22:00–04:00)"
             if night_cloud is not None else
             f"{chosen['name']} peak ≈ {peak_label} ({when}), textbook "
             f"ZHR {chosen['zhr']}/h from {chosen['radiant']}; night "
             f"cloud unavailable")
    facts += (f", moon {illum}% lit"
              + (f", night visibility ≈ {night_vis_km:g} km"
                 if night_vis_km is not None else "")
              + (f", clearest around {clearest['time']} "
                 f"({round(clearest['cloud'])}% cloud)"
                 if clearest and night_cloud is not None
                 and clearest["cloud"] < night_cloud - 15 else ""))
    actions = []
    if storm_veto and chosen["active"]:
        headline = (f"☄️ {chosen['name']} are active, but the thunderstorm "
                    f"veto wins — meteors from indoors only, if at all.")
    elif level == "promising":
        headline = (f"☄️ Stay out after true night: {chosen['name']} could "
                    f"give ≈ {per_hour} visible meteors an hour tonight.")
    elif level == "possible":
        headline = (f"☄️ Worth a look after dark: {chosen['name']} at "
                    f"≈ {per_hour} visible meteors an hour if the night "
                    f"cloud behaves.")
    elif level == "poor" and chosen["delta"] >= 2:
        headline = (f"☄️ {chosen['name']} are building toward the "
                    f"{peak_label} peak — tonight only ≈ {per_hour}/h, "
                    f"save the late night for the peak.")
    elif level == "poor" and chosen["delta"] <= -2:
        headline = (f"☄️ {chosen['name']} are fading after the "
                    f"{peak_label} peak — ≈ {per_hour}/h tonight.")
    elif level == "poor":
        headline = (f"☄️ {chosen['name']} are active but tonight only "
                    f"promises ≈ {per_hour}/h — moon or cloud is eating "
                    f"the show.")
    elif level == "upcoming":
        headline = (f"☄️ No shower tonight, but the {chosen['name']} peak "
                    f"(≈ {peak_label}, {when}) — {chosen['note']}.")
    else:
        headline = (f"☄️ Meteor-quiet tonight; next up is the "
                    f"{chosen['name']} peak ≈ {peak_label}.")
    if level in ("promising", "possible") and not storm_veto:
        actions = [
            {"icon": "🌌", "text": (
                f"Start after true night"
                + (f" ({astro})" if astro else "")
                + f"; the radiant in {chosen['radiant']} climbs through "
                  f"the night, so the hours before dawn are usually "
                  f"richest — recline, don't crane.")},
            {"icon": "🔴", "text": (
                "Give your eyes 20 minutes of darkness, use a red torch "
                "if you need light, and look ~45° away from the radiant "
                "— meteors streak longest there.")},
            {"icon": "🧣", "text": (
                "Standing still after midnight is colder than the ride "
                "home: blanket or the warmest layer you own, hot drink "
                "if you can.")}]
    return {"level": level, "shower": chosen["name"],
            "peak_date": chosen["peak"].isoformat(),
            "days_to_peak": chosen["delta"], "active": chosen["active"],
            "zhr": chosen["zhr"], "radiant": chosen["radiant"],
            "note": chosen["note"],
            "estimated_per_hour": per_hour if chosen["active"] else None,
            "night_cloud_pct": night_cloud,
            "night_visibility_km": night_vis_km,
            "moon_illumination_pct": illum,
            "true_night_at": astro,
            "headline": headline, "detail": f"Why: {facts}.",
            "actions": actions,
            "method": ("shower calendar × activity falloff from the peak, "
                       "discounted by forecast night cloud (22:00–04:00, "
                       "layers combined), moonlight washout, hemisphere "
                       "radiant access and night visibility; peak dates "
                       "are approximate and drift a day year to year")}


def aurora_watch(kp_rows, lat, lon, sunset_dt, twilight, moon,
                 night_cloud_pct=None, storm_veto=False):
    """After true night, a second sky: will the aurora reach this far?

    Geomagnetic activity is the one forecast the sunset score cannot
    see, so the agent also reads NOAA SWPC's planetary Kp forecast
    (3-hour blocks, about three days out). Where you stand matters
    magnetically, not geographically: geomagnetic latitude is worked
    out from a centred-dipole approximation (north magnetic pole
    80.65°N, 72.68°W), and the Kp needed for the auroral oval's
    equatorward edge — plus the ~1000 km you can see it from — to
    reach you falls as that latitude rises. Tonight's best Kp block
    between sunset and ten hours after is then judged against that
    threshold, discounted in words by forecast night cloud and
    moonlight. Beyond the Kp forecast horizon, or if the feed failed,
    the answer is an honest 'unknown', never an assumed quiet sky.
    The thunderstorm veto still wins."""
    pole_lat, pole_lon = 80.65, -72.68
    phi, lam = math.radians(lat), math.radians(lon)
    pp, pl = math.radians(pole_lat), math.radians(pole_lon)
    sin_mlat = (math.sin(phi) * math.sin(pp)
                + math.cos(phi) * math.cos(pp) * math.cos(lam - pl))
    mlat = math.degrees(math.asin(max(-1, min(1, sin_mlat))))
    required = max(0.0, min(9.0, (66 - abs(mlat)) / 2.4))
    # Bearing toward the nearer magnetic pole: where to look.
    t_lat, t_lon = (pole_lat, pole_lon) if lat >= 0 else (-pole_lat, pole_lon + 180)
    dlam = math.radians(t_lon - lon)
    y = math.sin(dlam) * math.cos(math.radians(t_lat))
    x = (math.cos(phi) * math.sin(math.radians(t_lat))
         - math.sin(phi) * math.cos(math.radians(t_lat)) * math.cos(dlam))
    look = round(math.degrees(math.atan2(y, x))) % 360
    look_compass = COMPASS8[round(look / 45) % 8]
    astro = next((p_["time"] for p_ in twilight["phases"]
                  if p_["key"] == "astronomical_dusk"), None)
    base = {"geomagnetic_latitude": round(mlat, 1),
            "required_kp": round(required, 1),
            "look_degrees": look, "look_compass": look_compass,
            "true_night_at": astro,
            "night_cloud_pct": night_cloud_pct,
            "moon_illumination_pct": moon["illumination_pct"],
            "method": ("NOAA SWPC Kp forecast (3-hour blocks) vs the Kp "
                       "this geomagnetic latitude needs, from a centred-"
                       "dipole approximation; night cloud and moonlight "
                       "judged in words, not hidden in the number")}
    blocks = []
    start = sunset_dt.astimezone(timezone.utc)
    for t_str, kp in kp_rows or []:
        try:
            t = datetime.fromisoformat(str(t_str).replace("Z", "+00:00"))
        except ValueError:
            continue
        if t.tzinfo is None:
            t = t.replace(tzinfo=timezone.utc)
        if start - timedelta(hours=3) <= t <= start + timedelta(hours=10):
            blocks.append((t, kp))
    if not blocks:
        return {**base, "level": "unknown", "kp_forecast": None,
                "kp_peak_local": None, "g_scale": None, "actions": [],
                "headline": ("🌌 Aurora unknown tonight — no Kp forecast "
                             "covers this night (the feed reaches ~3 days "
                             "out), so I won't guess."),
                "detail": (f"Why: geomagnetic latitude ≈ {mlat:.0f}°, so "
                           f"aurora here needs roughly Kp {required:.1f}+; "
                           f"check again inside the 3-day window.")}
    peak_t, peak_kp = max(blocks, key=lambda b: b[1])
    peak_local = peak_t.astimezone(sunset_dt.tzinfo)
    g = f"G{min(5, int(peak_kp) - 4)}" if peak_kp >= 5 else None
    margin = peak_kp - required
    if margin >= 1.5:
        level = "promising"
    elif margin >= 0:
        level = "possible"
    elif margin >= -1.5:
        level = "watch"
    else:
        level = "unlikely"
    cloud_note = ""
    if night_cloud_pct is not None and night_cloud_pct >= 70 \
            and level in ("promising", "possible"):
        cloud_note = (f" But night cloud ≈ {night_cloud_pct}% may hide "
                      f"it — gaps decide.")
    elif moon["illumination_pct"] >= 85 and level in ("promising", "possible"):
        cloud_note = (f" A {moon['illumination_pct']}% moon will wash out "
                      f"faint arcs; bright curtains still show.")
    facts = (f"Kp peaks ≈ {peak_kp:.1f}" + (f" ({g} storm)" if g else "")
             + f" in the block from {peak_local:%H:%M}; geomagnetic "
               f"latitude ≈ {mlat:.0f}° needs ≈ Kp {required:.1f}+"
             + (f"; night cloud ≈ {night_cloud_pct}%"
                if night_cloud_pct is not None else "")
             + f"; moon {moon['illumination_pct']}% lit")
    if storm_veto and level in ("promising", "possible", "watch"):
        headline = ("🌌 Aurora may be active, but the thunderstorm veto "
                    "wins — no night-sky trip tonight.")
    elif level == "promising":
        headline = (f"🌌 Aurora promising: Kp ≈ {peak_kp:.1f} should push "
                    f"the oval over you — face {look}° {look_compass} "
                    f"after true night" + (f" ({astro})" if astro else "")
                    + "." + cloud_note)
    elif level == "possible":
        headline = (f"🌌 Aurora possible low toward {look}° {look_compass}: "
                    f"Kp ≈ {peak_kp:.1f} just reaches this latitude — "
                    f"worth a dark-horizon check after true night"
                    + (f" ({astro})" if astro else "") + "." + cloud_note)
    elif level == "watch":
        headline = (f"🌌 Aurora close but probably short: Kp ≈ {peak_kp:.1f} "
                    f"vs ≈ {required:.1f} needed here — if it surges, "
                    f"look {look}° {look_compass}.")
    else:
        headline = (f"🌌 No aurora expected here tonight: Kp ≈ {peak_kp:.1f} "
                    f"is well under the ≈ {required:.1f} this latitude "
                    f"needs.")
    actions = []
    if level in ("promising", "possible") and not storm_veto:
        actions = [
            {"icon": "🧭", "text": (
                f"Find the darkest horizon toward {look}° {look_compass}, "
                f"away from streetlights; aurora here starts as a pale "
                f"arc or glow, not curtains overhead.")},
            {"icon": "📱", "text": (
                "Phone night mode, 3–10 s, braced: the camera sees faint "
                "green long before your eyes do — check the photo, then "
                "look again.")},
            {"icon": "🧣", "text": (
                "Substorms surge in bursts over 20–40 min: give it a "
                "patient half hour in the warmest layer you own rather "
                "than a two-minute glance.")}]
    return {**base, "level": level, "kp_forecast": round(peak_kp, 2),
            "kp_peak_local": f"{peak_local:%H:%M}", "g_scale": g,
            "margin": round(margin, 1),
            "headline": headline, "detail": f"Why: {facts}.",
            "actions": actions}


def iss_watch(tle_lines, lat, lon, sunset_dt, night_cloud_pct=None,
              storm_veto=False):
    """A man-made star: will the ISS cross tonight's dark sky, lit?

    The station is only naked-eye bright when three things line up: it
    passes high enough, it is still in sunlight up there, and you are
    in darkness down here — which is why visible passes cluster just
    after sunset and before dawn, exactly this coach's hours. The
    agent propagates the current CelesTrak TLE with Kepler's equation
    plus J2 secular drift (nodal regression, perigee precession, drag
    from the TLE mean-motion derivative) — stdlib only, no SGP4 — and
    scans sunset-30min to sunset+8h for passes above 10 degrees,
    testing each against Earth's shadow (cylinder model) and the
    observer's solar altitude. Mean elements without full SGP4 put
    the timing within a few minutes for a fresh TLE, so the pass is
    labelled approximate and the actions say to be out early. No TLE
    (feed failed) reports 'unknown', never an assumed empty sky. The
    thunderstorm veto still wins."""
    method = ("CelesTrak ISS TLE propagated with Kepler + J2 secular "
              "drift (no SGP4), Earth-shadow cylinder test and observer "
              "solar altitude; timing approximate to a few minutes — "
              "be out early")
    base = {"method": method, "night_cloud_pct": night_cloud_pct}
    if not tle_lines or len(tle_lines) < 2:
        return {**base, "level": "unknown", "pass": None, "actions": [],
                "headline": ("🛰️ ISS unknown tonight — the orbital-elements "
                             "feed didn't answer, so I won't guess a pass."),
                "detail": ("Why: a visible pass needs current orbital "
                           "elements; without them any time I named "
                           "would be fiction.")}
    try:
        l1, l2 = tle_lines[0], tle_lines[1]
        epoch_year = int(l1[18:20])
        epoch_year += 2000 if epoch_year < 57 else 1900
        epoch = (datetime(epoch_year, 1, 1, tzinfo=timezone.utc)
                 + timedelta(days=float(l1[20:32]) - 1))
        ndot_half = float(l1[33:43])  # rev/day^2, half the derivative
        incl = math.radians(float(l2[8:16]))
        raan0 = math.radians(float(l2[17:25]))
        ecc = float("0." + l2[26:33].strip())
        argp0 = math.radians(float(l2[34:42]))
        manom0 = math.radians(float(l2[43:51]))
        mm_rev_day = float(l2[52:63])
    except (ValueError, IndexError):
        return {**base, "level": "unknown", "pass": None, "actions": [],
                "headline": ("🛰️ ISS unknown tonight — the orbital "
                             "elements didn't parse, so no pass named."),
                "detail": "Why: unparseable TLE; a guessed pass is worse "
                          "than none."}
    mu, re_km, j2 = 398600.8, 6378.137, 1.08262668e-3
    n0 = mm_rev_day * 2 * math.pi / 86400  # rad/s
    a_km = (mu / n0 ** 2) ** (1 / 3)
    p_km = a_km * (1 - ecc ** 2)
    j2f = j2 * (re_km / p_km) ** 2 * n0
    raan_dot = -1.5 * j2f * math.cos(incl)
    argp_dot = 0.75 * j2f * (5 * math.cos(incl) ** 2 - 1)
    manom_dot = n0 + 0.75 * j2f * math.sqrt(1 - ecc ** 2) \
        * (3 * math.cos(incl) ** 2 - 1)
    ndot = ndot_half * 2 * 2 * math.pi / 86400 ** 2  # rad/s^2

    def sat_eci(dt_utc):
        t = (dt_utc - epoch).total_seconds()
        raan = raan0 + raan_dot * t
        argp = argp0 + argp_dot * t
        manom = manom0 + manom_dot * t + 0.5 * ndot * t * t
        ea = manom % (2 * math.pi)
        for _ in range(12):  # Newton on Kepler's equation (e ~ 0.001)
            ea -= (ea - ecc * math.sin(ea) - manom % (2 * math.pi)) \
                / (1 - ecc * math.cos(ea))
        nu = math.atan2(math.sqrt(1 - ecc ** 2) * math.sin(ea),
                        math.cos(ea) - ecc)
        r = a_km * (1 - ecc * math.cos(ea))
        u = argp + nu
        return (r * (math.cos(raan) * math.cos(u)
                     - math.sin(raan) * math.sin(u) * math.cos(incl)),
                r * (math.sin(raan) * math.cos(u)
                     + math.cos(raan) * math.sin(u) * math.cos(incl)),
                r * math.sin(u) * math.sin(incl))

    def sun_dir(dt_utc):
        jd = dt_utc.timestamp() / 86400 + 2440587.5
        n_days = jd - 2451545.0
        mean_long = math.radians((280.460 + 0.9856474 * n_days) % 360)
        anomaly = math.radians((357.528 + 0.9856003 * n_days) % 360)
        ecl = mean_long + math.radians(1.915) * math.sin(anomaly) \
            + math.radians(0.020) * math.sin(2 * anomaly)
        eps = math.radians(23.439 - 0.0000004 * n_days)
        return (math.cos(ecl), math.cos(eps) * math.sin(ecl),
                math.sin(eps) * math.sin(ecl))

    phi, lam = math.radians(lat), math.radians(lon)
    start = sunset_dt - timedelta(minutes=30)
    samples = []
    for k in range(int(8.5 * 3600 / 45) + 1):
        dt = start + timedelta(seconds=45 * k)
        utc = dt.astimezone(timezone.utc)
        jd = utc.timestamp() / 86400 + 2440587.5
        gmst = math.radians((280.46061837
                             + 360.98564736629 * (jd - 2451545.0)) % 360)
        lst = gmst + lam
        up = (math.cos(phi) * math.cos(lst), math.cos(phi) * math.sin(lst),
              math.sin(phi))
        east = (-math.sin(lst), math.cos(lst), 0.0)
        north = (-math.sin(phi) * math.cos(lst),
                 -math.sin(phi) * math.sin(lst), math.cos(phi))
        sat = sat_eci(utc)
        rel = tuple(sat[i] - 6371.0 * up[i] for i in range(3))
        rng = math.sqrt(sum(v * v for v in rel))
        alt = math.degrees(math.asin(
            sum(rel[i] * up[i] for i in range(3)) / rng))
        az = math.degrees(math.atan2(
            sum(rel[i] * east[i] for i in range(3)),
            sum(rel[i] * north[i] for i in range(3)))) % 360
        sd = sun_dir(utc)
        sun_alt = math.degrees(math.asin(
            max(-1, min(1, sum(sd[i] * up[i] for i in range(3))))))
        along = sum(sat[i] * sd[i] for i in range(3))
        perp2 = sum(v * v for v in sat) - along ** 2
        sunlit = along > 0 or perp2 > re_km ** 2
        samples.append({"dt": dt, "alt": alt, "az": az,
                        "sun_alt": sun_alt, "sunlit": sunlit,
                        "range_km": rng})
    passes, cur = [], []
    for smp in samples:
        if smp["alt"] >= 10:
            cur.append(smp)
        elif cur:
            passes.append(cur); cur = []
    if cur:
        passes.append(cur)
    def summarise(group):
        peak = max(group, key=lambda s_: s_["alt"])
        vis = [s_ for s_ in group
               if s_["sunlit"] and s_["sun_alt"] <= -4]
        return {"start": group[0]["dt"], "end": group[-1]["dt"],
                "peak": peak, "visible": bool(vis),
                "vis_peak": (max(vis, key=lambda s_: s_["alt"])
                             if vis else None),
                "vis_start": vis[0]["dt"] if vis else None,
                "vis_end": vis[-1]["dt"] if vis else None}
    summaries = [summarise(g) for g in passes]
    visible = [s_ for s_ in summaries if s_["visible"]]
    tle_age_days = round(
        (sunset_dt.astimezone(timezone.utc) - epoch).total_seconds()
        / 86400, 1)
    if not visible:
        nxt = summaries[0] if summaries else None
        why = ("no pass above 10° in the evening window"
               if not nxt else
               f"the {nxt['peak']['dt']:%H:%M} pass peaks at "
               f"{nxt['peak']['alt']:.0f}° but "
               + ("the station is in Earth's shadow"
                  if not nxt["peak"]["sunlit"] else
                  "your sky is still too bright"))
        return {**base, "level": "none", "pass": None, "actions": [],
                "tle_age_days": tle_age_days,
                "headline": ("🛰️ No visible ISS pass this evening — "
                             "the station crosses, but not lit over a "
                             "dark sky here."),
                "detail": (f"Why: scanned sunset-30min to +8h; {why}. "
                           f"Visible passes return when the orbit's "
                           f"geometry lines up with dusk.")}
    # Report the highest *visible* moment: a pass can peak after the
    # station enters Earth's shadow, and that peak nobody sees.
    best = max(visible, key=lambda s_: s_["vis_peak"]["alt"])
    peak = best["vis_peak"]
    cloudy = night_cloud_pct is not None and night_cloud_pct >= 70
    level = "promising" if peak["alt"] >= 30 and not cloudy else "possible"
    pass_info = {
        "visible_from": f"{best['vis_start']:%H:%M}",
        "peak_at": f"{peak['dt']:%H:%M}",
        "visible_until": f"{best['vis_end']:%H:%M}",
        "max_altitude_deg": round(peak["alt"]),
        "peak_azimuth_deg": round(peak["az"]) % 360,
        "peak_compass": COMPASS8[round(peak["az"] / 45) % 8],
        "range_km": round(peak["range_km"]),
        "sun_altitude_deg": round(peak["sun_alt"], 1)}
    cloud_note = (f" Night cloud ≈ {night_cloud_pct}% may hide it — "
                  f"gaps decide." if cloudy else "")
    if storm_veto:
        headline = (f"🛰️ The ISS makes a visible pass at "
                    f"{pass_info['peak_at']}, but the thunderstorm veto "
                    f"wins — watch from a window if it clears.")
    elif level == "promising":
        headline = (f"🛰️ ISS flyover tonight: visible from "
                    f"{pass_info['visible_from']}, peaking "
                    f"{pass_info['max_altitude_deg']}° up facing "
                    f"{pass_info['peak_azimuth_deg']}° "
                    f"{pass_info['peak_compass']} at "
                    f"{pass_info['peak_at']} — brighter than any star, "
                    f"no telescope needed.{cloud_note}")
    else:
        headline = (f"🛰️ ISS pass worth a look: peaking "
                    f"{pass_info['max_altitude_deg']}° up facing "
                    f"{pass_info['peak_azimuth_deg']}° "
                    f"{pass_info['peak_compass']} at "
                    f"{pass_info['peak_at']} (visible from "
                    f"{pass_info['visible_from']}).{cloud_note}")
    facts = (f"peak {pass_info['max_altitude_deg']}° at "
             f"{pass_info['peak_at']}, ≈{pass_info['range_km']} km away, "
             f"sun {pass_info['sun_altitude_deg']}° for you but still "
             f"lighting the station; TLE age {tle_age_days} days"
             + (f"; night cloud ≈ {night_cloud_pct}%"
                if night_cloud_pct is not None else ""))
    actions = []
    if not storm_veto:
        actions = [
            {"icon": "🧭", "text": (
                f"Be outside by {pass_info['visible_from']} facing "
                f"{pass_info['peak_azimuth_deg']}° "
                f"{pass_info['peak_compass']} and give it a few "
                f"minutes either side — the timing is approximate, "
                f"the pass itself lasts only minutes.")},
            {"icon": "✈️", "text": (
                "It looks like a fast, steady, silent star — no "
                "blinking (that's a plane), crossing the whole sky "
                "in about six minutes.")},
            {"icon": "📱", "text": (
                "For a photo: phone night mode on a tripod or wall, "
                "long exposure — the station draws a bright line "
                "across the frame.")}]
    return {**base, "level": level, "pass": pass_info,
            "tle_age_days": tle_age_days,
            "headline": headline, "detail": f"Why: {facts}.",
            "actions": actions}

def _mix_rgb(a, b, t):
    return tuple(round(a[i] + (b[i] - a[i]) * max(0.0, min(1.0, t))) for i in range(3))

def _hex(rgb):
    return "#%02x%02x%02x" % rgb

def rainbow_watch(h, i, sunset_dt, az, low, visibility_km):
    """The turn-around check: a rainbow needs rain opposite a low sun.

    Everyone stares west at golden hour; the agent also watches the
    antisolar point (sunset azimuth + 180°) in case showers are sitting
    in the east while the sun drops in the west. Chance is a transparent
    heuristic, never a promise: rain likelihood around sunset (peak
    probability and forecast liquid rain/showers in mm) × whether low
    cloud lets the sun through × visibility, capped at 85% because
    shower placement is exactly what forecasts get wrong."""
    def series(name):
        vals = h.get(name) or []
        return [vals[j] if j < len(vals) and vals[j] is not None else 0
                for j in range(max(0, i - 2), min(len(h.get("time") or []), i + 2))]
    probs = series("precipitation_probability")
    liquid = round(sum(series("rain")) + sum(series("showers")), 2)
    peak_prob = max(probs) if probs else 0
    rain_likelihood = peak_prob / 100 * 0.85
    if liquid > 0:
        rain_likelihood = max(rain_likelihood, min(0.95, 0.35 + liquid))
    sun_access = 0.08 if low >= 90 else max(0.15, 1 - low / 130)
    vis_factor = max(0.25, min(1.0, visibility_km / 12))
    chance = min(85, round(100 * rain_likelihood * sun_access * vis_factor))
    level = ("high" if chance >= 45 else "medium" if chance >= 25
             else "low" if chance >= 10 else "unlikely")
    look = (az + 180) % 360
    check_start = sunset_dt - timedelta(minutes=35)
    if level == "high":
        headline = f"Turn around at {check_start:%H:%M} — rainbow odds are real"
    elif level == "medium":
        headline = f"Worth a turn-around check at {check_start:%H:%M}"
    elif level == "low":
        headline = "Only a slim rainbow chance tonight"
    else:
        headline = "No rainbow setup tonight — keep your eyes west"
    if liquid <= 0 and peak_prob < 20:
        detail = (f"The forecast is dry around sunset (peak rain chance "
                  f"{peak_prob}%), so there is likely no rain curtain for "
                  f"the low sun to light up. If a shower pops up anyway, "
                  f"the bow would sit opposite the sun.")
    elif low >= 80:
        detail = (f"Rain is in play (peak chance {peak_prob}%, "
                  f"{liquid:g} mm forecast), but low cloud at {low}% will "
                  f"probably block the sun before it can light the shower.")
    else:
        detail = (f"Peak rain chance {peak_prob}% with {liquid:g} mm of "
                  f"rain/showers forecast around sunset, low cloud only "
                  f"{low}% and visibility {visibility_km:.0f} km — the "
                  f"ingredients can line up if a shower sits opposite "
                  f"the sun.")
    return {
        "chance_pct": chance, "level": level,
        "look_degrees": look,
        "look_compass": COMPASS8[round(look / 45) % 8],
        "look_compass_zh": COMPASS8_ZH[round(look / 45) % 8],
        "check_window": f"{check_start:%H:%M}–{sunset_dt:%H:%M}",
        "check_start_iso": check_start.isoformat(),
        "rain_probability_peak": peak_prob, "liquid_mm": liquid,
        "low_cloud_pct": low, "visibility_km": round(visibility_km, 1),
        "headline": headline, "detail": detail,
        "instruction": (f"Put the sun at your back and face {look}° "
                        f"{COMPASS8[round(look / 45) % 8]} — scan about 42° "
                        f"around that point; a phone wide-angle lens fits "
                        f"the whole arc."),
        "method": ("rain likelihood × sun access through low cloud × "
                   "visibility, capped at 85%; shower placement is the "
                   "uncertain part"),
    }

def palette(score, low, mid, high, aqi_value, visibility_km):
    """Tonight's predicted colour palette, from the same forecast.

    Five stops from zenith to afterglow. Saturation follows the score;
    high/mid cloud pulls the upper stops pink (that is the canvas that
    catches the colour), low cloud darkens the horizon stop, and haze
    (poor AQI or low visibility) drags the horizon toward amber-brown.
    It is a prediction to plan a photo or a palette around, labelled as
    such — the sky still gets the final say."""
    s = score / 100
    haze = 0.0
    if aqi_value is not None and aqi_value > 100:
        haze = min(1.0, (aqi_value - 100) / 100)
    if visibility_km < 10:
        haze = max(haze, (10 - visibility_km) / 10)
    canvas = max(mid, high) / 100  # cloud that can catch colour
    zenith = _mix_rgb((72, 86, 112), (34, 14, 80), s)
    upper = _mix_rgb(_mix_rgb((126, 130, 140), (168, 42, 91), s),
                     (255, 150, 170), 0.35 * canvas * s)
    middle = _mix_rgb((150, 145, 140), (247, 110, 80), s)
    horizon = _mix_rgb((172, 168, 158), (255, 170, 60), s)
    horizon = _mix_rgb(horizon, (150, 95, 55), 0.55 * haze)
    horizon = _mix_rgb(horizon, (52, 42, 76), 0.45 * low / 100)
    afterglow = _mix_rgb((140, 135, 130), (255, 205, 110), s)
    afterglow = _mix_rgb(afterglow, (200, 130, 70), 0.4 * haze)
    stops = [
        ("Zenith", zenith, "deep violet" if s >= 0.6 else "slate blue-grey"),
        ("Upper sky", upper, "fire-cloud pink" if canvas >= 0.25 and s >= 0.6
         else "dusty rose" if s >= 0.4 else "pale grey-rose"),
        ("Mid sky", middle, "ember coral" if s >= 0.6 else "muted apricot"),
        ("Horizon", horizon, "haze amber" if haze >= 0.4 else
         "low-cloud plum" if low >= 50 else
         "molten gold" if s >= 0.6 else "soft straw"),
        ("Afterglow", afterglow, "last-light honey" if s >= 0.6 else "fading cream"),
    ]
    return {"stops": [{"name": n, "hex": _hex(c), "tone": tone}
                      for n, c, tone in stops],
            "note": ("Predicted from score, cloud layers, air quality and "
                     "visibility — tap a swatch to copy its hex for a photo "
                     "edit or a design palette.")}


def colour_clock(d, lat, sunset_dt, score, low, mid, high, peak):
    """The evening as a clock of colours, not a single sunset minute.

    Colour follows the sun's altitude, so each phase is anchored on a
    standard solar altitude and timed with the same hour-angle maths as
    the twilight timeline: gold while the disc is up, honey as it
    touches down, ember at sunset, then the coral/magenta afterglow as
    the sun lights the cloud canvas from below, violet, and finally
    blue hour. Saturation follows the score, a real mid/high canvas
    pushes the magenta phase pinker, and low cloud darkens everything
    after sunset. The predicted peak-glow minute is marked in whichever
    phase it lands, so "don't leave at sunset" becomes "stay for the
    magenta phase at HH:MM". A phase the sun never reaches at this
    latitude tonight is omitted, never invented."""
    decl = math.radians(-23.44 * math.cos(
        math.radians(360 / 365 * (d.timetuple().tm_yday + 10))))
    phi = math.radians(max(-89.0, min(89.0, lat)))
    def hour_angle(alt_deg):
        cos_h = ((math.sin(math.radians(alt_deg))
                  - math.sin(phi) * math.sin(decl))
                 / max(1e-6, math.cos(phi) * math.cos(decl)))
        if cos_h < -1 or cos_h > 1:
            return None
        return math.degrees(math.acos(cos_h))
    base = hour_angle(-0.833)
    s = score / 100
    canvas = max(mid, high) / 100
    # key, label, icon, sun altitude, vivid colour, muted colour, photo tip
    specs = [
        ("gold", "Golden", "✨", 6.0, (255, 190, 80), (176, 168, 150),
         "long shadows, warm skin tones — portraits first"),
        ("honey", "Honey", "🍯", 2.0, (255, 150, 60), (168, 150, 132),
         "the disc drops toward the horizon — silhouettes sharpen"),
        ("ember", "Ember", "🔥", -0.833, (247, 110, 60), (158, 140, 130),
         "sunset itself — horizon colour at its warmest"),
        ("magenta", "Magenta", "💗", -2.5, (232, 72, 120), (150, 128, 134),
         "cloud canvas lit from below — the fire-cloud phase"),
        ("violet", "Violet", "💜", -4.5, (110, 70, 160), (118, 112, 130),
         "colour cools fast — last saturated sky, city lights on"),
        ("blue", "Blue hour", "🔵", -6.0, (52, 80, 150), (96, 104, 122),
         "even blue light — reflections and lit windows balance"),
    ]
    phases = []
    for key, label, icon, alt, vivid, muted, tip in specs:
        h = hour_angle(alt)
        if h is None or base is None:
            continue
        mins = round((h - base) / 15 * 60)
        colour = _mix_rgb(muted, vivid, s)
        if key == "magenta":
            colour = _mix_rgb(colour, (255, 150, 185), 0.35 * canvas * s)
        if alt < 0:  # low cloud eats the afterglow first
            colour = _mix_rgb(colour, (58, 50, 70), 0.4 * low / 100)
        phases.append({"key": key, "label": label, "icon": icon,
                       "sun_altitude_deg": alt,
                       "time": f"{sunset_dt + timedelta(minutes=mins):%H:%M}",
                       "minutes_from_sunset": mins,
                       "hex": _hex(colour), "tip": tip,
                       "is_peak_phase": False})
    peak_phase = None
    for idx, p in enumerate(phases):
        nxt = phases[idx + 1]["minutes_from_sunset"] \
            if idx + 1 < len(phases) else None
        if p["minutes_from_sunset"] <= peak["offset_minutes"] and \
                (nxt is None or peak["offset_minutes"] < nxt):
            p["is_peak_phase"] = True
            peak_phase = p
    magenta = next((p for p in phases if p["key"] == "magenta"), None)
    if score >= 60 and magenta:
        headline = (f"Stay for the magenta phase at {magenta['time']} — "
                    f"peak glow ≈ {peak['peak_time']} lands in the "
                    f"{peak_phase['label'].lower()} phase"
                    + (", after most people have left."
                       if peak_phase["minutes_from_sunset"] > 0 else "."))
    elif score >= 40 and magenta:
        headline = (f"A modest sky still turns: magenta ≈ "
                    f"{magenta['time']}, peak glow ≈ {peak['peak_time']} "
                    f"({peak_phase['label'].lower()} phase).")
    elif phases:
        headline = ("Colours stay muted tonight — the clock still runs "
                    f"({phases[0]['label'].lower()} {phases[0]['time']} → "
                    f"{phases[-1]['label'].lower()} {phases[-1]['time']}), "
                    "just without the saturation.")
    else:
        headline = "Colour phases unavailable for this latitude tonight."
    return {"phases": phases, "headline": headline,
            "peak_phase": peak_phase["key"] if peak_phase else None,
            "magenta_at": magenta["time"] if magenta else None,
            "note": ("Phase times from solar altitude (gold +6° → blue "
                     "hour −6°); saturation from tonight's score, cloud "
                     "canvas and low cloud — a prediction, not a promise.")}

def ride_wind(wind, direction, gusts, az, ride_minutes):
    """Headwind or tailwind on each leg of the ride, from wind direction.

    The outbound heading is the sunset compass direction and the ride
    home is its opposite, so the same wind that fights you out usually
    pushes you home (or vice versa). The along-track component is
    wind * cos(wind-from minus heading): positive fights you, negative
    helps. A strong outbound headwind earns an honest leave-earlier
    buffer; hard gusts earn a handling warning for the dark ride home."""
    if direction is None:
        return None
    def leg(heading):
        along = wind * math.cos(math.radians(direction - heading))
        kind = ("headwind" if along >= 8 else
                "tailwind" if along <= -8 else "crosswind")
        return {"heading_degrees": round(heading) % 360,
                "along_kmh": round(along), "kind": kind}
    out, home = leg(az), leg(az + 180)
    buffer = 10 if out["along_kmh"] >= 20 else 5 if out["along_kmh"] >= 10 else 0
    gust = round(gusts) if gusts is not None else None
    if buffer:
        summary = (f"Outbound {out['kind']} {out['along_kmh']} km/h — leave "
                   f"{buffer} min earlier than the plan to keep the best window.")
    elif out["kind"] == "tailwind":
        summary = (f"Tailwind out ({abs(out['along_kmh'])} km/h push) — but "
                   f"the ride home faces it, so save some legs.")
    elif home["kind"] == "tailwind":
        summary = "Crosswind out, tailwind home — the dark leg gets the push."
    else:
        summary = "Mostly crosswind both ways — no big help or hindrance."
    if gust is not None and gust >= 40:
        summary += f" Gusts to {gust} km/h: grip the bars, watch side streets."
    return {"wind_from_degrees": round(direction) % 360,
            "wind_from": COMPASS8[round(direction / 45) % 8],
            "gusts_kmh": gust, "outbound": out, "home": home,
            "leave_buffer_minutes": buffer, "summary": summary}

def glare_coach(d, lat, sunset_dt, leave_dt, arrive_dt, az, low, mid, high,
                visibility_km, score, storm_veto=False):
    """Low-sun glare on the ride out — the hazard a good score creates.

    The clearer the western sky, the more likely a rider heading toward
    the sunset is staring into a sun sitting at eye level, and the more
    likely oncoming drivers are too. Solar altitude at leave/arrive is
    recovered from the same hour-angle geometry as the twilight timeline
    (anchored on the forecast sunset, no extra API call); forecast cloud
    then decides whether direct sun plausibly reaches the road. The
    agent does not know the visitor's route, so it says plainly that
    this applies to legs ridden toward the sunset direction. A
    stay-home or storm-veto evening has no outbound ride to warn about.
    """
    base = {"applicable": False, "level": "none", "actions": [],
            "method": ("solar altitude from hour-angle geometry anchored "
                       "on the forecast sunset, direct-sun chance from "
                       "forecast low/mid/high cloud and visibility")}
    if storm_veto or score < 40:
        base["headline"] = ("No outbound ride tonight, so no low-sun glare "
                            "to plan around.")
        return base
    decl = math.radians(-23.44 * math.cos(
        math.radians(360 / 365 * (d.timetuple().tm_yday + 10))))
    phi = math.radians(max(-89.0, min(89.0, lat)))
    cos_h = ((math.sin(math.radians(-0.833))
              - math.sin(phi) * math.sin(decl))
             / max(1e-6, math.cos(phi) * math.cos(decl)))
    if cos_h < -1 or cos_h > 1:
        base["level"] = "unknown"
        base["headline"] = ("Sun-path geometry is degenerate at this "
                            "latitude tonight — glare not assessed, "
                            "never assumed away.")
        return base
    sunset_h = math.degrees(math.acos(cos_h))

    def altitude(dt):
        # 15° of hour angle per hour before the anchored sunset.
        h = math.radians(sunset_h
                         - (sunset_dt - dt).total_seconds() / 240)
        sin_alt = (math.sin(phi) * math.sin(decl)
                   + math.cos(phi) * math.cos(decl) * math.cos(h))
        return math.degrees(math.asin(max(-1, min(1, sin_alt))))

    alt_leave, alt_arrive = altitude(leave_dt), altitude(arrive_dt)
    # Direct sun reaching the road: low cloud blocks it outright,
    # mid/high cloud mostly diffuses it, thick haze softens the disc.
    direct = ((1 - low / 100) * (1 - 0.35 * mid / 100)
              * (1 - 0.20 * high / 100))
    if visibility_km < 3:
        direct *= 0.55
    elif visibility_km < 8:
        direct *= 0.8
    # Glare peaks with the sun 1–8° up: at eye level, under a visor's
    # edge. Higher sun is easier to shade; below the horizon it is gone.
    def eye_factor(alt):
        if alt <= 0:
            return 0.0
        if alt < 1:
            return 0.55 + 0.45 * alt
        if alt <= 8:
            return 1.0
        return max(0.15, 1 - (alt - 8) / 14)
    risk = direct * max(eye_factor(alt_leave), eye_factor(alt_arrive))
    level = ("high" if risk >= 0.55 else "medium" if risk >= 0.32
             else "low" if risk >= 0.14 else "none")
    facing = f"{round(az) % 360}° {COMPASS8[round(az / 45) % 8]}"
    if level == "high":
        headline = (f"Glare risk high on the ride out: the sun drops from "
                    f"{alt_leave:.0f}° to {alt_arrive:.0f}° up while you "
                    f"ride, near eye level toward {facing}, and low cloud "
                    f"({low}%) is too thin to block it.")
        actions = [
            {"icon": "🕶️", "text": "Sunglasses or a cap brim for the ride "
             "out — and clear lenses or bare eyes for the dark ride home; "
             "swap at the spot, not on the move."},
            {"icon": "🚗", "text": "Oncoming drivers face the same sun and "
             "may not see you: front light on before dark, hi-vis if you "
             "have it, extra care at junctions."},
            {"icon": "🌳", "text": "Prefer a shaded parallel street or the "
             "tree-lined side where you can; slow down where the road "
             "turns straight into the sun."}]
    elif level == "medium":
        headline = (f"Glare risk medium on the ride out: sun "
                    f"{alt_leave:.0f}°→{alt_arrive:.0f}° up toward "
                    f"{facing}, with gaps in the cloud likely to let it "
                    f"through in bursts.")
        actions = [
            {"icon": "🕶️", "text": "Bring sunglasses or a cap brim; swap "
             "to clear lenses at the spot for the ride home."},
            {"icon": "🚗", "text": "Drivers heading into the sun may miss "
             "you — front light on early, care at junctions."}]
    elif level == "low":
        headline = (f"Glare risk low: sun {alt_leave:.0f}°→"
                    f"{alt_arrive:.0f}° up toward {facing}, mostly "
                    f"softened by cloud or haze.")
        actions = [{"icon": "🧢", "text": "A cap brim is plenty; no "
                    "special glare plan needed."}]
    else:
        headline = (f"No real glare expected on the ride out — cloud or "
                    f"haze should keep the low sun ({alt_leave:.0f}°→"
                    f"{alt_arrive:.0f}° up) off the road.")
        actions = []
    return {**base, "applicable": True, "level": level,
            "risk_pct": round(100 * risk),
            "direct_sun_pct": round(100 * direct),
            "sun_altitude_leave_deg": round(alt_leave, 1),
            "sun_altitude_arrive_deg": round(alt_arrive, 1),
            "facing_degrees": round(az) % 360,
            "headline": headline, "actions": actions,
            "note": ("Applies to legs ridden toward the sunset direction; "
                     "your actual route may turn away from it. Never "
                     "stare at the sun to check.")}

def choose_spot(score, wind, rain, aqi_value, visibility_km):
    """The agent picks tonight's spot from the conditions, not the calendar:
    an exceptional, calm, clear evening earns the hilltop; a strong score
    gets the open lakeside horizon; wind, rain or poor air pull it back to
    the nearest sheltered spot; a poor sky keeps the closest option for a
    passing glance. Returns (spot tuple, reason)."""
    lakeside, riverside, wetland, hilltop = SPOTS
    if score < 40:
        return riverside, "closest spot — tonight is only worth a passing glance"
    if wind >= 25:
        return riverside, f"sheltered and the shortest ride back in {round(wind)} km/h wind"
    if rain >= 20:
        return riverside, f"nearest spot, quick retreat if the {rain}% rain chance lands"
    if aqi_value is not None and aqi_value > 100:
        return riverside, f"shortest ride while the air is poor (US AQI {aqi_value})"
    if score >= 85 and wind < 15 and visibility_km >= 20:
        return hilltop, "exceptional, calm and clear — worth the climb for the panorama"
    if score >= 70:
        return lakeside, "open horizon and water reflections for a strong sky"
    return wetland, "boardwalk foreground for a middling sky, without the longest ride"

# view quality, wind exposure (0 sheltered – 1 fully exposed), trade-off,
# and the evening that would make this spot the winner instead
_SPOT_TRAITS = [
    (88, 0.7, "open horizon + water reflections; exposed shore",
     "a strong 70+ sky with no pull-back weather"),
    (62, 0.25, "sheltered, shortest ride; plainer horizon",
     "wind, rain, poor air, or a sky not worth a long ride"),
    (78, 0.45, "boardwalk foreground; narrower sky than the lake",
     "a middling sky that does not earn the longest ride"),
    (100, 1.0, "full panorama; longest ride, a climb, most exposed",
     "an exceptional 85+ evening, calm and clear"),
]

def spot_options(score, wind, rain, aqi_value, visibility_km, chosen):
    """Rank every spot for tonight, not just the winner.

    Each spot is scored on view quality (worth more when the sky itself
    is good) minus ride cost, wind exposure, rain-retreat distance, poor
    -air riding and wasted panorama in low visibility — the same forces
    choose_spot reasons with, made visible. The page shows the ranking
    with each spot's trade-off, how close the runner-up came, and what
    kind of evening would put the runner-up on top instead."""
    pullback = (score < 40 or wind >= 25 or rain >= 20
                or (aqi_value is not None and aqi_value > 100))
    ranked = []
    for (name, name_zh, ride), (view, exposure, tradeoff, wins_when) \
            in zip(SPOTS, _SPOT_TRAITS):
        fit = view * (0.35 + 0.65 * score / 100)
        fit -= (ride - 20) * (1.2 if score < 40 else 0.55)
        if name == "Hilltop viewing deck" and score < 85:
            fit -= 6  # the climb only pays on an exceptional evening
        if wind > 12:
            fit -= (wind - 12) * exposure * 0.9
        if wind >= 25:
            fit -= exposure * 10
        if rain >= 20:
            fit -= (ride - 15) * 0.7 + exposure * 5
        if aqi_value is not None and aqi_value > 100:
            fit -= (ride - 15) * 0.6
        if name == "Hilltop viewing deck" and visibility_km < 20:
            fit -= (20 - visibility_km) * 1.2
        if name == "Lakeside east shore" and visibility_km < 10:
            fit -= (10 - visibility_km) * 0.8
        if pullback and name == "Riverside park lawn":
            fit += 18
        if not pullback:
            if score >= 85 and wind < 15 and visibility_km >= 20 \
                    and name == "Hilltop viewing deck":
                fit += 12
            elif score >= 70 and name == "Lakeside east shore":
                fit += 8
            elif score < 70 and name == "Wetland boardwalk":
                fit += 10
        # Fit is shown as a 0–100 bar, so keep it on that scale: stacked
        # penalties could otherwise print -110 (or 101 on a perfect
        # evening) beside a percentage bar. Margin/gap below are then
        # computed from the same numbers the visitor sees.
        ranked.append({"name": name, "name_zh": name_zh,
                       "ride_minutes": ride,
                       "fit": max(0, min(100, round(fit))),
                       "tradeoff": tradeoff, "wins_when": wins_when,
                       "chosen": name == chosen[0]})
    ranked.sort(key=lambda x: -x["fit"])
    top, runner = ranked[0], ranked[1]
    margin = top["fit"] - runner["fit"]
    for i, o in enumerate(ranked):
        o["rank"] = i + 1
        o["gap_to_top"] = top["fit"] - o["fit"]
    if margin <= 5:
        headline = (f"Close call: {top['name']} edges {runner['name']} "
                    f"by {margin} — either works tonight.")
    else:
        headline = (f"{top['name']} wins by {margin} over "
                    f"{runner['name']} tonight.")
    return {"headline": headline, "margin": margin,
            "runner_up": runner["name"],
            "switch_if": (f"{runner['name']} takes over on "
                          f"{runner['wins_when']}."),
            "options": ranked}

COMPASS8 = ["N", "NE", "E", "SE", "S", "SW", "W", "NW"]
COMPASS8_ZH = ["北", "东北", "东", "东南", "南", "西南", "西", "西北"]

def _score_parts(mh, low, rain, vis, low_before):
    return {
        "mid_high_cloud": 35 if 25 <= mh <= 65 else max(0, 35 - abs(mh - 45) // 2),
        "low_cloud": 25 if low <= 20 else max(0, 25 - (low - 20) * 2 // 3),
        "clear_west": 20 if rain < 20 else max(0, 20 - rain // 5),
        "visibility": 15 if vis >= 15 else max(0, int(vis)),
        # trend: is low cloud clearing into sunset? (was low_before 2h earlier)
        "trend": max(0, min(5, round(2.5 + (low_before - low) / 20))),
    }

def _score_total(parts, low, rain):
    score = sum(parts.values())
    if low >= 80 or rain >= 80:
        score = min(score, 39)
    return max(0, min(100, score))

def _decision(score):
    return "GO" if score >= 60 else "MAYBE" if score >= 40 else "SKIP"

STORM_CODES = {95: "thunderstorm", 96: "thunderstorm with slight hail",
               99: "thunderstorm with heavy hail"}

def storm_watch(h, i, event="sunset"):
    """Lightning outranks colour: the safety veto.

    The score only ever saw cloud, rain probability and visibility, so a
    dramatic storm sky could earn a GO and send someone cycling into a
    thunderstorm. Now the hourly WMO weather code is checked around the
    event: a thunderstorm (95/96/99) in the core window — the hour
    before, the event hour, the hour after, which covers the ride out,
    the viewing and the ride home — caps the score at 39 (SKIP) however
    good the sky looks, and the uncapped sky score is kept visible so
    the veto is transparent, not a fudge. A storm only in the outer
    hours is a watch, not a veto: timing matters, so the re-check
    decides. No weather-code data means no veto and an honest 'unknown',
    never an assumed all-clear."""
    codes = h.get("weather_code") or []
    times = h.get("time") or []
    entries = []
    for j in range(max(0, i - 2), min(len(codes), i + 3)):
        code = codes[j]
        if code in STORM_CODES:
            entries.append({"offset_hours": j - i,
                            "time": times[j][11:16] if j < len(times) else None,
                            "code": code, "label": STORM_CODES[code],
                            "core": abs(j - i) <= 1})
    core = [e for e in entries if e["core"]]
    outer = [e for e in entries if not e["core"]]
    known = any(c is not None for c in codes[max(0, i - 2):i + 3])
    if core:
        level = "veto"
        storm_times = ", ".join(e["time"] for e in core if e["time"])
        hail = any(e["code"] in (96, 99) for e in core)
        last_j = i + core[-1]["offset_hours"]
        earliest_out = None
        try:
            # Standard lightning guidance: wait 30 minutes after the
            # last thunder. The forecast only resolves hours, so count
            # from the end of the last storm hour, then add the 30.
            earliest_out = (datetime.fromisoformat(times[last_j])
                            + timedelta(minutes=90)).strftime("%H:%M")
        except Exception:
            pass
        headline = (f"⛈️ Thunderstorm{' with hail' if hail else ''} forecast "
                    f"around {event} ({storm_times}) — safety veto: stay in, "
                    "whatever the sky score says.")
        detail = ("Lightning beats colour every time, so I cap this at "
                  "39/100 (SKIP): no ride out, no hilltop, no lakeside. "
                  "Watch from indoors"
                  + (f", and don't head out before {earliest_out} — and then "
                     "only if no thunder has been heard for 30 minutes."
                     if earliest_out else "."))
    elif outer:
        level = "watch"
        storm_times = ", ".join(e["time"] for e in outer if e["time"])
        when = ("earlier" if outer[0]["offset_hours"] < 0 else "later")
        headline = (f"⛈️ Thunderstorm forecast {when} ({storm_times}), "
                    f"clear of the {event} window for now — timing is "
                    "everything, so the re-check decides.")
        detail = ("No veto yet: the storm sits outside the ride-out / "
                  "viewing / ride-home window. If it slides into that "
                  "window at the re-check, the veto applies and the plan "
                  "becomes stay-in.")
        earliest_out = None
    elif known:
        level = "clear"
        storm_times = ""
        earliest_out = None
        headline = f"No thunderstorm forecast around {event}."
        detail = ("Checked the hourly weather code across the ride-out, "
                  "viewing and ride-home window — no lightning in it.")
    else:
        level = "unknown"
        storm_times = ""
        earliest_out = None
        headline = "Thunderstorm check unavailable right now."
        detail = ("The forecast carried no weather-code data, so no "
                  "safety veto could be applied — check the sky yourself "
                  "before riding out.")
    return {"level": level, "veto": level == "veto", "event": event,
            "storm_hours": entries, "storm_times": storm_times,
            "earliest_out": earliest_out, "headline": headline,
            "detail": detail, "cap": 39 if level == "veto" else None,
            "sky_score_before_cap": None, "cap_applied": False,
            "method": ("WMO weather codes 95/96/99 in the hour before, "
                       "the event hour and the hour after cap the score "
                       "at 39; storms only in the outer hours are a watch")}

def what_if(score, mh, low, rain, vis, low_before, storm_veto=False):
    """Counterfactuals, scored with the exact same formula: what single
    change would flip (or cement) tonight's call? An agent that shows its
    work should also show what would change its mind."""
    scenarios = []
    def add(label, mh2=mh, low2=low, rain2=rain, vis2=vis):
        s = _score_total(_score_parts(mh2, low2, rain2, vis2, low_before), low2, rain2)
        if abs(s - score) >= 3:
            scenarios.append({"label": label, "score": s, "delta": s - score,
                              "decision": _decision(s),
                              "flips": _decision(s) != _decision(score)})
    if low > 20:
        add(f"low cloud clears from {low}% to 20%", low2=20)
    if not 25 <= mh <= 65:
        add(f"mid/high cloud canvas moves from {mh}% to an ideal 45%", mh2=45)
    if rain >= 20:
        add(f"rain risk drops from {rain}% to under 20%", rain2=10)
    if vis < 15:
        add(f"visibility improves from {vis:.0f} km to 15 km+", vis2=15)
    if low < 80:
        worse = min(80, low + 30)
        add(f"low cloud thickens from {low}% to {worse}%", low2=worse)
    if 25 <= mh <= 65:
        add(f"mid/high canvas fades from {mh}% to 5%", mh2=5)
    scenarios.sort(key=lambda x: -abs(x["delta"]))
    scenarios = scenarios[:4]
    if storm_veto:
        return {"headline": ("⛈️ No cloud change overrides the thunderstorm "
                             "safety veto — these scenarios describe the sky "
                             "only, and the call stays SKIP while lightning "
                             "is in the window."),
                "scenarios": scenarios}
    flips = [s for s in scenarios if s["flips"] and s["delta"] > 0]
    drops = [s for s in scenarios if s["flips"] and s["delta"] < 0]
    if flips:
        f = flips[0]
        headline = (f"If {f['label']}, tonight flips {_decision(score)} → "
                    f"{f['decision']} ({score} → {f['score']}/100).")
    elif score >= 60 and drops:
        f = drops[0]
        headline = (f"Tonight's GO is fragile: if {f['label']}, it flips to "
                    f"{f['decision']} ({score} → {f['score']}/100).")
    elif score >= 60:
        headline = "No single realistic change flips tonight's GO — the call is robust."
    else:
        headline = "No single fix rescues tonight; it would take more than one thing changing."
    return {"headline": headline, "scenarios": scenarios}

def decision_trigger(score, mh, low, rain, vis, low_before, recheck_time,
                     storm_veto=False):
    """One number to watch at the pre-sunset re-check.

    Low cloud is the layer that most often seals the west, so scan it
    0-100% through the exact scoring formula (other layers held at the
    current forecast) and find the threshold where the call changes.
    That turns the 60-minutes-before re-check from "look again" into a
    pre-committed trigger: the agent states in advance what evidence
    would make it upgrade, downgrade, or admit low cloud alone cannot
    rescue the evening."""
    def score_at(low2):
        return _score_total(_score_parts(mh, low2, rain, vis, low_before),
                            low2, rain)
    if storm_veto:
        return {"recheck_at": recheck_time, "current_low_pct": low,
                "threshold_low_pct": None, "target_decision": None,
                "best_score_if_low_clears": score_at(0),
                "headline": ("⛈️ The re-check question tonight is not low "
                             "cloud, it is lightning: the veto lifts only "
                             "if the thunderstorm leaves the sunset window "
                             "entirely — then I re-score the sky from "
                             "scratch."),
                "note": ("Storm veto active; the low-cloud threshold is "
                         "suspended until the weather code clears.")}
    go = [x for x in range(101) if score_at(x) >= 60]
    maybe = [x for x in range(101) if score_at(x) >= 40]
    go_max = max(go) if go else None
    maybe_max = max(maybe) if maybe else None
    best = score_at(0)
    if score >= 60:
        threshold, target = go_max, "GO"
        headline = (f"GO holds while the "
                    f"updated sunset-hour low cloud stays ≤ {threshold}% "
                    f"(now forecast {low}%). Above that I downgrade the "
                    f"call before you leave.")
    elif go_max is not None:
        threshold, target = go_max, "GO"
        headline = (f"This flips to GO if "
                    f"the updated sunset-hour low cloud drops to "
                    f"≤ {threshold}% (now forecast {low}%). Until then, "
                    f"don't commit to the ride.")
    elif score >= 40:
        threshold, target = maybe_max, "MAYBE"
        headline = (f"Low cloud alone can't make this a GO — even at 0% "
                    f"it scores {best}/100. MAYBE holds while low cloud stays "
                    f"≤ {threshold}% (now forecast {low}%).")
    elif maybe_max is not None:
        threshold, target = maybe_max, "MAYBE"
        headline = (f"This only reaches "
                    f"MAYBE if low cloud drops to ≤ {threshold}% (now "
                    f"forecast {low}%); GO is out of reach on low cloud "
                    f"alone (best {best}/100).")
    else:
        threshold, target = None, None
        headline = (f"No low-cloud outcome rescues this: even at 0% it "
                    f"scores {best}/100 — no re-check rescue to wait for.")
    return {"recheck_at": recheck_time, "current_low_pct": low,
            "threshold_low_pct": threshold, "target_decision": target,
            "best_score_if_low_clears": best, "headline": headline,
            "note": ("Threshold from the same scoring formula, holding "
                     "mid/high cloud, rain and visibility at the current "
                     "forecast; the re-check re-scores everything.")}

def model_check(w, sunset_hour_iso, score, rain, vis, low_before,
                recheck_time, storm_veto=False):
    """Cross-examine tonight's call with two independent weather models.

    ICON (DWD) and GFS (NOAA) each re-score the sunset hour from their
    own cloud layers through the exact same formula (rain and visibility
    held at the main forecast, so only the clouds disagree). Agreement
    means the GO/MAYBE/SKIP call is not one model's fluke; a split means
    tonight is genuinely unsettled and the pre-sunset re-check is the
    one that counts."""
    rows = []
    for label, series in (w.get("_models") or {}).items():
        try:
            j = series["time"].index(sunset_hour_iso)
            low = series["cloud_cover_low"][j]
            mid = series["cloud_cover_mid"][j]
            high = series["cloud_cover_high"][j]
            if low is None or mid is None or high is None:
                continue
            before = series["cloud_cover_low"][max(0, j - 2)]
            s = _score_total(
                _score_parts(max(mid, high), low, rain, vis,
                             low_before if before is None else before),
                low, rain)
            if storm_veto:  # the veto caps every model's call alike
                s = min(s, 39)
            rows.append({"model": label, "score": s,
                         "decision": _decision(s),
                         "low": low, "mid_high": max(mid, high)})
        except Exception:
            continue
    if not rows:
        return {"available": False, "models": [], "agreement": None,
                "headline": ("Second-opinion models are unavailable right "
                             "now — this call rests on the main forecast "
                             "alone."),
                "note": "ICON/GFS cross-check could not be loaded."}
    scores = [score] + [r["score"] for r in rows]
    spread = max(scores) - min(scores)
    same_call = all(r["decision"] == _decision(score) for r in rows)
    detail = ", ".join(f"{r['model']} {r['score']}" for r in rows)
    if same_call and spread <= 12:
        agreement = "strong"
        headline = (f"Independent models agree ({detail} vs main {score}) "
                    f"— the {_decision(score)} call is not a one-model "
                    "fluke.")
    elif same_call:
        agreement = "broad"
        headline = (f"Models land on the same {_decision(score)} call "
                    f"({detail} vs main {score}) but spread {spread} "
                    "points — direction agreed, exact score less certain.")
    else:
        agreement = "split"
        headline = (f"Models disagree ({detail} vs main {score}) — "
                    "tonight is genuinely unsettled, so the "
                    f"{recheck_time} re-check matters more than usual.")
    return {"available": True, "models": rows, "agreement": agreement,
            "spread": spread, "main_score": score, "headline": headline,
            "note": ("ICON (DWD) and GFS (NOAA) re-scored from their own "
                     "cloud layers with the same formula; rain and "
                     "visibility held at the main forecast.")}

def contingency_plan(score, trigger, rainbow, moon, spot_name, leave_by,
                     peak, az, best_window, storm=None):
    """Plan A / B / C, decided before the sky does.

    A single GO/MAYBE/SKIP call is brittle: one cloud bank at the wrong
    minute and the evening feels wasted. So the agent pre-commits to a
    decision tree built from its own modules — the re-check low-cloud
    trigger decides Plan A, the rainbow watch and tonight's moon shape
    Plan B if the west seals over, and Plan C protects tomorrow (dawn
    patrol or the week's best evening, filled in by assess()). At the
    re-check there is nothing to deliberate: read the low cloud, follow
    the branch."""
    thr = trigger.get("threshold_low_pct")
    recheck = trigger.get("recheck_at")
    veto = bool(storm and storm.get("veto"))
    if veto:
        a_cond = f"The thunderstorm is still in the sunset window at the {recheck} re-check"
        a_act = ("Stay in — the safety veto stands however good the sky "
                 "looks. Window-watch only"
                 + (f", and no heading out before {storm['earliest_out']} "
                    "even then." if storm.get("earliest_out") else "."))
    elif score >= 60 and thr is not None:
        a_cond = f"At the {recheck} re-check, low cloud ≤ {thr}%"
        a_act = (f"Ride to {spot_name} — leave by {leave_by}, face "
                 f"{az}° {COMPASS8[round(az / 45) % 8]}, peak glow "
                 f"≈ {peak['peak_time']}.")
    elif thr is not None and trigger.get("target_decision") == "GO":
        a_cond = f"At the {recheck} re-check, low cloud drops to ≤ {thr}%"
        a_act = (f"Upgrade to GO: ride to {spot_name}, leave by "
                 f"{leave_by}, face {az}° {COMPASS8[round(az / 45) % 8]}.")
    elif score >= 40:
        a_cond = "The sky holds roughly as forecast"
        a_act = (f"Only if you're already out: glance {az}° "
                 f"{COMPASS8[round(az / 45) % 8]} during {best_window}, "
                 f"no special trip.")
    else:
        a_cond = "Nothing dramatic changes by the re-check"
        a_act = ("Stay home — practise today's phrase and save the ride "
                 "for a sky that earns it.")
    if veto:
        # A rainbow hunt outdoors is exactly what the veto forbids.
        b_cond = "The storm sky turns dramatic anyway"
        b_act = (f"Enjoy it from indoors — storm light through a window "
                 f"during {best_window}, then tonight's moon once it "
                 f"clears: {moon['phase'].lower()}, "
                 f"{moon['illumination_pct']}% lit.")
    elif rainbow["chance_pct"] >= 25:
        b_cond = "Low cloud seals the west, but showers sit opposite"
        b_act = (f"Turn around {rainbow['check_window']}: face "
                 f"{rainbow['look_degrees']}° {rainbow['look_compass']} "
                 f"for the {rainbow['chance_pct']}% rainbow chance — the "
                 f"eastern sky rescues the evening.")
    elif rainbow["chance_pct"] >= 10:
        b_cond = "The west disappoints and a shower pops up opposite"
        b_act = (f"Quick turn-around check {rainbow['check_window']} "
                 f"facing {rainbow['look_degrees']}° "
                 f"{rainbow['look_compass']} ({rainbow['chance_pct']}% "
                 f"rainbow chance), then call it a night.")
    else:
        b_cond = "The west seals over with no rainbow setup"
        b_act = (f"Window glance during {best_window}, then tonight's "
                 f"moon: {moon['phase'].lower()}, "
                 f"{moon['illumination_pct']}% lit — {moon['verdict']}.")
    branches = [
        {"label": "Plan A", "icon": "🌇", "condition": a_cond,
         "action": a_act},
        {"label": "Plan B", "icon": "⛈️" if veto else
         "🌈" if rainbow["chance_pct"] >= 10 else "🌙",
         "condition": b_cond, "action": b_act},
        {"label": "Plan C", "icon": "🛟",
         "condition": "Tonight is a write-off",
         "action": ("Protect tomorrow: check the dawn-patrol call and "
                    "the week planner before setting any alarm.")},
    ]
    headline = (f"Decide at {recheck}, not at sunset: read the updated "
                f"low cloud and follow the branch — no dithering while "
                f"the light goes.")
    return {"headline": headline, "decide_at": recheck,
            "branches": branches,
            "note": ("Built from the re-check trigger, rainbow watch and "
                     "moon modules; Plan C is completed with tomorrow's "
                     "dawn and the week's best evening.")}

def peak_glow(h, i, sunset_dt, score):
    """The minute the colour should be strongest — not just "sunset".

    Sunset is when the disc drops; the glow usually peaks minutes later,
    when the sun lights mid/high cloud from below. Sample every 5 minutes
    from 45 before to 40 after sunset: interpolate the hourly cloud/rain/
    visibility layers, re-score each sample with the same formula, and
    weight it by a solar factor whose centre moves later when there is a
    real mid/high canvas to light and earlier when low cloud is sealing
    the west. Honest model, labelled a prediction — but it stops people
    leaving at sunset, five minutes before the best of it."""
    import math
    hour_start = sunset_dt.replace(minute=0, second=0, microsecond=0)
    def interp(key, at, scale=1.0):
        arr = h.get(key) or []
        if not arr:
            return 0
        x = i + (at - hour_start).total_seconds() / 3600
        lo = max(0, min(len(arr) - 1, int(math.floor(x))))
        hi = max(0, min(len(arr) - 1, lo + 1))
        frac = max(0.0, min(1.0, x - lo))
        a = arr[lo] or 0
        b = arr[hi] or 0
        return (a + (b - a) * frac) / scale
    low_before = h["cloud_cover_low"][max(0, i - 2)] or 0
    mh_now = max(h["cloud_cover_mid"][i] or 0, h["cloud_cover_high"][i] or 0)
    low_now = h["cloud_cover_low"][i] or 0
    canvas = _score_parts(mh_now, low_now, 0, 15, low_before)["mid_high_cloud"] / 35
    centre = -2 + 13 * canvas - 12 * low_now / 100
    curve = []
    for off in range(-45, 41, 5):
        at = sunset_dt + timedelta(minutes=off)
        low = interp("cloud_cover_low", at)
        mh = max(interp("cloud_cover_mid", at), interp("cloud_cover_high", at))
        rain = interp("precipitation_probability", at)
        vis = interp("visibility", at, 1000)
        sky = _score_total(_score_parts(mh, low, rain, vis, low_before), low, rain)
        sigma = 20 if off < centre else 15
        solar = math.exp(-((off - centre) ** 2) / (2 * sigma ** 2))
        curve.append({"offset_minutes": off, "time": f"{at:%H:%M}",
                      "intensity": round(sky * (0.35 + 0.65 * solar)),
                      "low": round(low), "mid_high": round(mh)})
    peak = max(curve, key=lambda c: c["intensity"])
    thresh = 0.92 * peak["intensity"]
    idx = curve.index(peak)
    a = idx
    while a > 0 and curve[a - 1]["intensity"] >= thresh:
        a -= 1
    b = idx
    while b < len(curve) - 1 and curve[b + 1]["intensity"] >= thresh:
        b += 1
    rel = ("at sunset" if peak["offset_minutes"] == 0 else
           f"{abs(peak['offset_minutes'])} min {'after' if peak['offset_minutes'] > 0 else 'before'} sunset")
    if score >= 60:
        headline = (f"Peak glow ≈ {peak['time']} ({rel}) — be framed by "
                    f"{curve[a]['time']}, don't leave before {curve[b]['time']}.")
    elif score >= 40:
        headline = (f"If you go, the best of a modest sky is ≈ {peak['time']} "
                    f"({rel}); the strong-glow window is {curve[a]['time']}–{curve[b]['time']}.")
    else:
        headline = (f"Even the peak (≈ {peak['time']}, {rel}) stays muted tonight — "
                    "this curve is why I said stay home.")
    if peak["low"] <= low_now - 10:
        why = f"low cloud thins {low_now}%→{peak['low']}% into the peak"
    elif peak["low"] >= 50:
        why = f"low cloud ({peak['low']}%) caps the glow, so the peak comes early and flat"
    elif 25 <= peak["mid_high"] <= 65:
        why = f"a {peak['mid_high']}% mid/high canvas catches the light from below after the disc drops"
    elif peak["mid_high"] < 25:
        why = "little mid/high cloud to hold the colour, so it fades fast after sunset"
    else:
        why = f"thick mid/high cloud ({peak['mid_high']}%) spreads the colour wide"
    return {"peak_time": peak["time"], "offset_minutes": peak["offset_minutes"],
            "relative": rel, "intensity": peak["intensity"],
            "window": f"{curve[a]['time']}–{curve[b]['time']}",
            "window_start": curve[a]["time"], "window_end": curve[b]["time"],
            "window_end_offset": curve[b]["offset_minutes"],
            "headline": headline, "why": why, "curve": curve}

def phrase_for_date(d):
    """The phrase (and its meaning quiz) assigned to a calendar date.
    Deterministic by day-of-year, so past days can be rebuilt exactly —
    that is what lets yesterday's phrase resurface in the review deck."""
    pi = d.timetuple().tm_yday % len(PHRASES)
    phrase = PHRASES[pi]
    distractors = [PHRASES[(pi + 3) % len(PHRASES)][1],
                   PHRASES[(pi + 7) % len(PHRASES)][1]]
    answer_at = d.timetuple().tm_yday % 3
    quiz_options = distractors[:answer_at] + [phrase[1]] + distractors[answer_at:]
    return ({"en": phrase[0], "zh": phrase[1], "note": phrase[2],
             "pronunciation": phrase[3], "example": phrase[4]},
            {"question": "What does today's phrase mean?",
             "options": quiz_options, "answer": answer_at})

def phrase_review(today_str, days=3):
    """Spaced repetition, agent-style: the last few days' phrases come
    back for a quick recall check, so a phrase is not learned once and
    forgotten. Rebuilt from the date alone — nothing is stored server-side."""
    base = date.fromisoformat(today_str)
    out = []
    for back in range(1, days + 1):
        d = base - timedelta(days=back)
        phrase, _ = phrase_for_date(d)
        out.append(dict(phrase, date=d.isoformat(), days_ago=back))
    return out

def _shutter_label(seconds):
    if seconds >= 1:
        return f"{seconds:.1f}".rstrip("0").rstrip(".") + "s"
    standard = [2000, 1000, 500, 250, 125, 60, 30, 15, 8, 4, 2]
    denom = min(standard, key=lambda d: abs(math.log2(d * seconds)))
    return f"1/{denom}"

def _camera_settings(ev, fnum):
    """Pick the lowest ISO that keeps the shutter hand-holdable (≤1/60)
    at this aperture and scene brightness (EV at ISO 100)."""
    for iso in (100, 200, 400, 800, 1600, 3200):
        seconds = fnum ** 2 / (2 ** ev * iso / 100)
        if seconds <= 1 / 60 or iso == 3200:
            return {"aperture": fnum, "iso": iso,
                    "shutter": _shutter_label(seconds),
                    "text": f"f/{fnum:g} · ISO {iso} · {_shutter_label(seconds)}"}

def camera_coach(score, low, mid, high, vis, aqi_value, peak):
    """Exposure starting points for tonight, from the same forecast.

    Scene brightness (EV) falls as low cloud seals the west, the mid/high
    canvas thickens and haze eats visibility; colour temperature warms
    with the score and cools under a grey low-cloud lid. Honest estimates
    to start from — the histogram still has the final say. The one piece
    of advice that matters most: lock white balance at daylight, or auto
    WB will neutralise exactly the colour you rode out for."""
    mh = max(mid, high)
    ev = 11.8 - 2.4 * low / 100 - 0.9 * mh / 100 \
        - max(0.0, 10 - vis) / 10 * 0.8 \
        - (0.4 if aqi_value is not None and aqi_value > 100 else 0)
    ev = round(max(6.5, min(12.0, ev)) * 2) / 2
    kelvin = 6000 - 22 * score + (300 if low >= 70 else 0) \
        - (300 if aqi_value is not None and aqi_value > 100 else 0)
    kelvin = int(round(max(3600, min(6500, kelvin)) / 100.0)) * 100
    sky_comp = -1.0 if score >= 75 else -0.7 if score >= 40 else -0.3
    rows = [
        {"shot": "🌇 Sky colour", "time": peak["peak_time"],
         "settings": _camera_settings(ev, 8),
         "phone": f"tap the brightest sky, lock focus/exposure, {sky_comp:+.1f} EV",
         "why": "protect the highlights — blown colour never comes back"},
        {"shot": "🌳 Silhouette", "time": peak["peak_time"],
         "settings": _camera_settings(ev + 1.7, 8),
         "phone": "expose for the sky, −1.7 EV, let the foreground go black",
         "why": "a clean black shape reads better than a muddy half-lit one"},
        {"shot": "🧍 Backlit portrait", "time": peak["peak_time"],
         "settings": _camera_settings(ev - 1.3, 2.8),
         "phone": "tap the face, +0.7 EV, or add fill from a second phone torch",
         "why": "the face sits ~1–2 stops under the sky; expose for the person"},
        {"shot": "🌆 Afterglow", "time": peak["window_end"],
         "settings": _camera_settings(ev - 2.2, 5.6),
         "phone": "night mode or brace the phone — light falls ~2 stops after peak",
         "why": "the blue-hour balance; colours deepen as the scene darkens"},
    ]
    if score >= 40:
        headline = (f"Scene ≈ {kelvin}K, EV{ev:g} at peak {peak['peak_time']} — "
                    "lock white balance at daylight (≈5500K) so auto WB "
                    "doesn't wash out the colour you came for.")
    else:
        headline = (f"Flat light, scene ≈ {kelvin}K, EV{ev:g} at "
                    f"{peak['peak_time']} — these settings suit moody "
                    "close-ups and reflections better than the wide sky.")
    return {"ev": ev, "kelvin": kelvin, "headline": headline, "rows": rows,
            "method": ("EV from low cloud, mid/high canvas, visibility and "
                       "haze; colour temperature from the score, a grey "
                       "low-cloud lid and haze. Starting points only — "
                       "check the histogram and bracket.")}


def long_exposure_coach(cam, score, peak, storm_veto=False):
    """Long-exposure & ND-filter coach: stretch tonight's light on purpose.

    The camera coach freezes the evening; this one smears it. From the
    same scene EV it works out the unfiltered shutter at f/8 ISO 100,
    then how many stops of ND glass turn that into 1 s of silky ripples,
    5 s of glassy water and 30 s of streaked cloud — naming the standard
    filter (ND8/64/1000) for each, and admitting when even an ND1000 is
    not enough and the honest move is to wait for afterglow, when the
    scene is ~2.2 stops darker and every target gets cheaper. Phones
    fake it with Live Photo long exposure; no filter to buy."""
    ev = cam["ev"]
    base = 64.0 / 2 ** ev          # f/8, ISO 100, seconds
    glow_base = 64.0 / 2 ** (ev - 2.2)
    def nd_for(target, start):
        stops = math.log2(target / start)
        if stops <= 0.25:
            return 0, start
        whole = int(math.ceil(stops - 0.25))
        return whole, start * 2 ** whole
    rows = []
    for target, label, use in (
            (1, "🌊 Silky ripples", "softens chop, keeps cloud shape"),
            (5, "🪞 Glassy water", "flattens a lake into a mirror"),
            (30, "☁️ Streaked cloud", "clouds smear along their drift")):
        stops, got = nd_for(target, base)
        glow_stops, _ = nd_for(target, glow_base)
        if stops == 0:
            recipe = f"no ND needed — already {_shutter_label(base)}"
        elif stops > 10:
            recipe = (f"beyond an ND1000 at peak; at afterglow "
                      f"{peak['window_end']} it needs "
                      f"{glow_stops} stops (ND{2 ** glow_stops})")
        else:
            recipe = (f"{stops}-stop ND{2 ** stops} → "
                      f"{_shutter_label(got)}"
                      + (f"; afterglow needs only {glow_stops} "
                         f"stop{'s' if glow_stops != 1 else ''}"
                         if glow_stops < stops else ""))
        rows.append({"target_seconds": target, "label": label,
                     "nd_stops": stops, "nd_filter": 2 ** stops,
                     "result_seconds": round(got, 2),
                     "afterglow_nd_stops": glow_stops,
                     "recipe": recipe, "use": use})
    glass = rows[1]
    if storm_veto:
        level = "vetoed"
        headline = ("Thunderstorm veto — no tripod work tonight; "
                    "lightning outranks silky water.")
    elif score >= 60:
        level = "promising"
        headline = (f"Worth packing the tripod: at peak {peak['peak_time']} "
                    f"(EV{ev:g}) f/8 ISO 100 gives {_shutter_label(base)}, "
                    f"and {glass['recipe']} for glassy water.")
    elif score >= 40:
        level = "possible"
        headline = (f"If you go, a tripod earns its weight: f/8 ISO 100 "
                    f"gives {_shutter_label(base)} at peak, and "
                    f"{glass['recipe']} turns water to glass.")
    else:
        level = "low"
        headline = (f"Flat light still long-exposes well: f/8 ISO 100 "
                    f"gives {_shutter_label(base)}; {glass['recipe']} "
                    "for moody water even under a grey lid.")
    return {"level": level, "ev": ev,
            "base_shutter": _shutter_label(base),
            "base_seconds": round(base, 3),
            "headline": headline, "rows": rows,
            "phone": ("phone: Live Photo → Long Exposure, or night mode "
                      "braced on a wall — no ND to buy"),
            "method": ("ND stops = log2(target / unfiltered shutter) at "
                       "f/8 ISO 100 from the camera coach's scene EV, "
                       "rounded up to a standard filter; afterglow is "
                       "~2.2 stops darker. Tripod, 2 s timer, and cover "
                       "the viewfinder past ~5 s.")}

def shadow_coach(d, lat, sunset_dt, az, low, mid, high, score, peak,
                 storm_veto=False):
    """Shadow & portrait-light coach: where the light actually falls.

    Camera settings say how to expose; they do not say where to stand.
    From the same solar geometry as the twilight timeline this works
    out the sun's altitude through the golden window, so a shadow's
    length (height / tan altitude) and direction (opposite the sun's
    azimuth at that minute) are known before arrival — then it turns
    tonight's sunset azimuth into three portrait setups with exact
    compass directions: backlit silhouette, raking side light, and
    warm front light. Forecast cloud decides whether hard shadows
    exist at all: a sealed low-cloud lid means soft, directionless
    light and the coach says so instead of promising long shadows.
    """
    decl = math.radians(-23.44 * math.cos(math.radians(
        360 / 365 * (d.timetuple().tm_yday + 10))))
    phi = math.radians(max(-89.0, min(89.0, lat)))
    def hour_angle(alt_deg):
        cos_h = ((math.sin(math.radians(alt_deg))
                  - math.sin(phi) * math.sin(decl))
                 / max(1e-6, math.cos(phi) * math.cos(decl)))
        if cos_h < -1 or cos_h > 1:
            return None
        return math.degrees(math.acos(cos_h))
    base = hour_angle(-0.833)
    direct_pct = round(100 * (1 - low / 100) * (1 - 0.5 * mid / 100)
                       * (1 - 0.25 * high / 100))
    rows = []
    if base is not None:
        for label, offset in (("Golden hour", -60), ("Half hour out", -30),
                              ("Best window", -17),
                              ("Peak glow", peak["offset_minutes"])):
            h_ang = math.radians(base + offset / 4.0)  # 15°/hour
            sin_alt = (math.sin(phi) * math.sin(decl)
                       + math.cos(phi) * math.cos(decl) * math.cos(h_ang))
            alt = math.degrees(math.asin(max(-1, min(1, sin_alt))))
            if alt <= 0.3:
                continue
            cos_a = ((math.sin(decl) - math.sin(math.radians(alt))
                      * math.sin(phi))
                     / max(1e-6, math.cos(math.radians(alt))
                           * math.cos(phi)))
            sun_az = 360 - math.degrees(math.acos(max(-1, min(1, cos_a))))
            shadow_dir = round(sun_az + 180) % 360
            mult = 1 / math.tan(math.radians(alt))
            rows.append({
                "label": label,
                "time": f"{sunset_dt + timedelta(minutes=offset):%H:%M}",
                "sun_altitude_deg": round(alt, 1),
                "shadow_multiple": round(min(mult, 99), 1),
                "shadow_degrees": shadow_dir,
                "shadow_compass": COMPASS8[round(shadow_dir / 45) % 8]})
    peak_row = next((r for r in rows if r["label"] == "Peak glow"), None) \
        or next((r for r in rows if r["label"] == "Best window"), None) \
        or (rows[-1] if rows else None)
    mult_txt = (">25" if peak_row and peak_row["shadow_multiple"] > 25
                else f"{peak_row['shadow_multiple']:g}" if peak_row else "")
    side_a, side_b = (az + 90) % 360, (az - 90) % 360
    setups = [
        {"icon": "🌇", "name": "Backlit silhouette",
         "camera_degrees": az,
         "camera_compass": COMPASS8[round(az / 45) % 8],
         "how": "subject between you and the sun; expose for the sky"},
        {"icon": "↔️", "name": "Raking side light",
         "camera_degrees": side_a,
         "camera_compass": COMPASS8[round(side_a / 45) % 8],
         "how": (f"or face {side_b}° {COMPASS8[round(side_b / 45) % 8]} — "
                 "sun rakes across faces and texture, half in shade")},
        {"icon": "☀️", "name": "Warm front light",
         "camera_degrees": (az + 180) % 360,
         "camera_compass": COMPASS8[round((az + 180) % 360 / 45) % 8],
         "how": "sun behind you; faces glow warm, sky behind them is plain"},
    ]
    if storm_veto:
        level = "veto"
        headline = ("No shadow play tonight — the thunderstorm veto keeps "
                    "you indoors; this geometry is for the next clear "
                    "evening.")
    elif not rows:
        level = "unknown"
        headline = ("The sun's path tonight is too shallow to call shadow "
                    "lengths honestly — judge the light on the spot.")
    elif direct_pct < 25:
        level = "soft"
        headline = (f"Soft, directionless light tonight: only ≈{direct_pct}% "
                    "direct sun gets through the cloud, so shadows will be "
                    "faint smudges, not lines — flattering for faces, "
                    "useless for shadow geometry.")
    elif score < 40:
        level = "passing"
        headline = (f"If you pass a viewpoint anyway, at {peak_row['time']} "
                    f"shadows stretch ≈{mult_txt}× "
                    f"their height toward {peak_row['shadow_degrees']}° "
                    f"{peak_row['shadow_compass']} — the one shot a flat "
                    "sky still offers.")
    else:
        level = "long"
        headline = (f"At {peak_row['label'].lower()} ({peak_row['time']}) the sun sits "
                    f"{peak_row['sun_altitude_deg']:g}° up, so shadows "
                    f"stretch ≈{mult_txt}× their "
                    f"height toward {peak_row['shadow_degrees']}° "
                    f"{peak_row['shadow_compass']} — line a subject up "
                    "along that shadow for the classic golden-hour frame.")
    return {"level": level, "direct_sun_pct": direct_pct,
            "headline": headline, "rows": rows, "setups": setups,
            "method": ("Sun altitude/azimuth from solar geometry anchored "
                       "on the forecast sunset; shadow length = height / "
                       "tan(altitude), direction opposite the sun. Direct-"
                       "sun share from forecast low/mid/high cloud — thin "
                       "cloud softens shadow edges before it shortens "
                       "them.")}

def ride_home(h, i, sunset_dt, best_end, spot, score, twilight, rw, moon):
    """The leg every sunset plan forgets: getting home in the dark.

    The outbound plan is timed to the minute, yet the return is when it
    is coldest, darkest and — if the wind fought you out — either a push
    or a slog. This interpolates the hourly feels-like temperature, rain
    chance and gusts to the actual departure/arrival minutes, works out
    which twilight phase each end of the ride falls in, stretches the
    ride for a homebound headwind, and turns that into a back-by time
    plus the checks that matter (lights, a layer for the temperature
    drop since sunset, rain shell, gust handling). A stay-home evening
    honestly reports that there is no ride home to plan."""
    hour_start = sunset_dt.replace(minute=0, second=0, microsecond=0)
    def interp(key, at):
        arr = h.get(key) or []
        if not arr:
            return None
        x = i + (at - hour_start).total_seconds() / 3600
        lo = max(0, min(len(arr) - 1, int(math.floor(x))))
        hi = max(0, min(len(arr) - 1, lo + 1))
        frac = max(0.0, min(1.0, x - lo))
        a, b = arr[lo], arr[hi]
        if a is None and b is None:
            return None
        a = b if a is None else a
        b = a if b is None else b
        return a + (b - a) * frac
    depart = best_end
    home_wind = (rw or {}).get("home") or {}
    along = home_wind.get("along_kmh", 0)
    extra = 10 if along >= 20 else 5 if along >= 10 else 0
    ride_minutes = spot[2] + extra
    arrive = depart + timedelta(minutes=ride_minutes)
    feels_sunset = interp("apparent_temperature", sunset_dt)
    feels_home = interp("apparent_temperature", arrive)
    drop = (round(feels_sunset - feels_home)
            if feels_sunset is not None and feels_home is not None else None)
    rain_vals = [v for v in (interp("precipitation_probability", depart),
                             interp("precipitation_probability", arrive))
                 if v is not None]
    rain = round(max(rain_vals)) if rain_vals else None
    gust_vals = [v for v in (interp("wind_gusts_10m", depart),
                             interp("wind_gusts_10m", arrive))
                 if v is not None]
    gusts = round(max(gust_vals)) if gust_vals else None
    phases = {p["key"]: p["minutes_from_sunset"] for p in twilight["phases"]}
    def darkness(at):
        off = (at - sunset_dt).total_seconds() / 60
        if phases.get("astronomical_dusk") is not None and off >= phases["astronomical_dusk"]:
            return "true night"
        if phases.get("nautical_dusk") is not None and off >= phases["nautical_dusk"]:
            return "nautical dusk"
        if phases.get("civil_dusk") is not None and off >= phases["civil_dusk"]:
            return "after blue hour"
        return "blue hour"
    dark_depart, dark_arrive = darkness(depart), darkness(arrive)
    if score < 40:
        return {"applicable": False, "depart": f"{depart:%H:%M}",
                "headline": ("No ride home to plan — tonight is a window "
                             "glance, so the warm room is the destination."),
                "checks": []}
    checks = []
    if dark_arrive != "blue hour" or dark_depart != "blue hour":
        moon_note = (f" Moonlight ({moon['illumination_pct']}% lit) helps "
                     "on unlit paths." if moon["illumination_pct"] >= 70
                     else " Little moonlight to help on unlit paths."
                     if moon["illumination_pct"] <= 20 else "")
        checks.append({"icon": "🔦", "text": (
            f"Lights on from the start: you leave in {dark_depart} and "
            f"arrive in {dark_arrive}.{moon_note}")})
    else:
        checks.append({"icon": "🔦", "text": (
            "Still blue hour when you get back — lights on anyway for "
            "traffic, but the path itself stays readable.")})
    if drop is not None and (drop >= 3 or (feels_home is not None and feels_home <= 5)):
        checks.append({"icon": "🧥", "text": (
            (f"Feels-like drops {drop}°C from sunset "
             f"({round(feels_sunset)}°C) to home ({round(feels_home)}°C)"
             if drop >= 3 else
             f"It will feel like {round(feels_home)}°C on the way home")
            + " — pack the layer you will want at the end, not the start.")})
    elif feels_home is not None:
        checks.append({"icon": "🌡️", "text": (
            f"Feels like {round(feels_home)}°C by the time you are home — "
            "no big temperature cliff tonight.")})
    if rain is not None and rain >= 30:
        checks.append({"icon": "🌧️", "text": (
            f"Rain chance reaches {rain}% on the way home — waterproof "
            "shell where you can reach it without unpacking.")})
    if gusts is not None and gusts >= 40:
        checks.append({"icon": "💨", "text": (
            f"Gusts to {gusts} km/h in the dark — slow for side streets "
            "and gaps in hedges.")})
    if extra:
        checks.append({"icon": "⏱️", "text": (
            f"Homebound headwind ({along} km/h) stretches the ride by "
            f"~{extra} min — already counted in the back-by time.")})
    elif along <= -10:
        checks.append({"icon": "🍃", "text": (
            f"Tailwind home ({abs(along)} km/h push) — enjoy it, but do "
            "not spend it on speed in the dark.")})
    headline = (f"Leave the spot at {depart:%H:%M}, back home by "
                f"{arrive:%H:%M} ({ride_minutes} min ride"
                + (f", incl. {extra} min headwind allowance" if extra else "")
                + f") — {dark_depart} out, {dark_arrive} in.")
    return {"applicable": True, "depart": f"{depart:%H:%M}",
            "back_by": f"{arrive:%H:%M}", "ride_minutes": ride_minutes,
            "headwind_extra_minutes": extra,
            "feels_like_sunset_c": round(feels_sunset) if feels_sunset is not None else None,
            "feels_like_home_c": round(feels_home) if feels_home is not None else None,
            "temperature_drop_c": drop,
            "rain_probability": rain, "gusts_kmh": gusts,
            "darkness_depart": dark_depart, "darkness_arrive": dark_arrive,
            "headline": headline, "checks": checks,
            "note": ("Feels-like, rain and gusts interpolated to your "
                     "departure/arrival minutes; darkness from the "
                     "twilight timeline.")}


def fog_frost_watch(h, i, sunset_dt, score):
    """Fog and frost: the ride-home hazards the sky score cannot see.

    A clear, calm sunset is exactly the setup that lets the ground cool
    to the dew point after dark — fog forming on the ride home, and in
    winter frost or ice on bridges and shaded corners. The agent watches
    the temperature/dew-point spread, humidity, visibility and wind
    from the sunset hour through the next three hours: a spread closing
    to ~1°C with saturated, calm air means fog is likely; air at or
    below freezing with moisture to deposit means frost. Missing
    dew-point data reports 'unknown', never an assumed all-clear."""
    temps = h.get("temperature_2m") or []
    dews = h.get("dew_point_2m") or []
    rhs = h.get("relative_humidity_2m") or []
    viss = h.get("visibility") or []
    winds = h.get("wind_speed_10m") or []
    times = h.get("time") or []
    rows = []
    for j in range(i, min(len(times), i + 4)):
        temp = temps[j] if j < len(temps) else None
        dew = dews[j] if j < len(dews) else None
        if temp is None or dew is None:
            continue
        rows.append({
            "time": times[j][11:16], "temp": temp, "spread": temp - dew,
            "rh": rhs[j] if j < len(rhs) else None,
            "vis_km": (viss[j] / 1000 if j < len(viss)
                       and viss[j] is not None else None),
            "wind": winds[j] if j < len(winds) else None})
    if not rows:
        return {"level": "unknown", "fog_level": "unknown",
                "frost_level": "unknown",
                "headline": "Fog/frost check unavailable right now.",
                "detail": ("The forecast carried no dew-point data, so "
                           "no fog or frost call could be made — check "
                           "for mist and icy patches yourself after dark."),
                "actions": [], "worst_time": None,
                "min_spread_c": None, "min_temp_c": None,
                "max_rh_pct": None, "min_visibility_km": None,
                "method": "temperature/dew-point spread + humidity + "
                          "visibility + wind, sunset hour to +3 h"}
    worst = min(rows, key=lambda r: r["spread"])
    min_spread = round(worst["spread"], 1)
    min_temp = round(min(r["temp"] for r in rows), 1)
    rh_vals = [r["rh"] for r in rows if r["rh"] is not None]
    max_rh = round(max(rh_vals)) if rh_vals else None
    vis_vals = [r["vis_km"] for r in rows if r["vis_km"] is not None]
    min_vis = round(min(vis_vals), 1) if vis_vals else None
    calm = all((r["wind"] or 0) < 15 for r in rows)
    if (min_vis is not None and min_vis < 1) or \
            (min_spread <= 1.0 and (max_rh or 0) >= 95 and calm):
        fog = "high"
    elif min_spread <= 2.0 and (max_rh or 0) >= 90:
        fog = "medium"
    elif min_spread <= 3.0 and (max_rh or 0) >= 85:
        fog = "low"
    else:
        fog = "none"
    if min_temp <= 0 and min_spread <= 3.0:
        frost = "high"
    elif min_temp <= 2 and min_spread <= 1.5:
        frost = "medium"
    elif min_temp <= 3 and min_spread <= 2.5:
        frost = "low"
    else:
        frost = "none"
    rank = {"none": 0, "low": 1, "medium": 2, "high": 3}
    level = max((fog, frost), key=lambda x: rank[x])
    facts = (f"temperature/dew-point spread closes to {min_spread}°C "
             f"around {worst['time']}"
             + (f", humidity up to {max_rh}%" if max_rh is not None else "")
             + (f", visibility down to {min_vis} km"
                if min_vis is not None else "")
             + f", coldest {min_temp}°C in the window")
    actions = []
    if fog in ("high", "medium"):
        actions.append({"icon": "🌫️", "text": (
            "Fog likely on the way home: lights + reflective gear, "
            "slow down, and expect drivers to see you late.")})
    if frost in ("high", "medium"):
        actions.append({"icon": "🧊", "text": (
            "Frost/ice risk: bridges, shaded corners and painted lines "
            "freeze first — brake early, corner upright.")})
    if level in ("high", "medium") and score >= 40:
        actions.append({"icon": "⏱️", "text": (
            "Budget extra minutes for the ride home; do not chase the "
            "back-by time through fog or on icy patches.")})
    if level == "high":
        headline = ("🌫️ Fog/frost warning for after dark — the clear "
                    "sunset sky is the setup, not the all-clear.")
    elif level == "medium":
        headline = ("🌫️ Fog or frost is possible after dark — plan the "
                    "ride home for it.")
    elif level == "low":
        headline = "Slight fog/frost risk after dark, nothing that changes the plan."
    else:
        headline = "No fog or frost setup after dark tonight."
    if score < 40 and level in ("high", "medium"):
        detail = (f"No ride tonight, but note it for the morning: {facts}.")
    else:
        detail = f"Why: {facts}."
    return {"level": level, "fog_level": fog, "frost_level": frost,
            "headline": headline, "detail": detail, "actions": actions,
            "worst_time": worst["time"], "min_spread_c": min_spread,
            "min_temp_c": min_temp, "max_rh_pct": max_rh,
            "min_visibility_km": min_vis,
            "method": ("temperature/dew-point spread + humidity + "
                       "visibility + wind, sunset hour to +3 h; a spread "
                       "near 1°C in saturated calm air forms fog, "
                       "freezing air with moisture deposits frost")}


def ground_watch(h, di, i, score, az, temp_c, wind_kmh):
    """The ground remembers today's rain even when the sky has cleared.

    Everyone scores the sky; nobody scores the pavement. Rain that fell
    earlier in the day decides two things at sunset: whether puddles
    will mirror the sky (the best free foreground there is) and whether
    the ride is on wet, slippery surfaces. Hourly rain/showers from
    midnight to the sunset hour are decayed with a drying half-life
    that shortens in warm, windy air, giving a wetness index in
    millimetre-equivalents. Missing rain data reports 'unknown', never
    an assumed dry road."""
    rain = h.get("rain") or []
    showers = h.get("showers") or []
    times = h.get("time") or []
    if not rain and not showers:
        return {"state": "unknown", "reflection": "unknown",
                "headline": "Ground check unavailable right now.",
                "detail": ("The forecast carried no hourly rain amounts, "
                           "so I cannot tell whether the ground will be "
                           "wet — look for puddles yourself."),
                "actions": [], "rain_today_mm": None, "wetness_mm": None,
                "last_rain_at": None, "hours_since_rain": None,
                "method": "hourly rain/showers since midnight, decayed "
                          "by a drying half-life"}
    start = di * 24
    hourly = []
    for j in range(start, i + 1):
        mm = ((rain[j] if j < len(rain) and rain[j] is not None else 0)
              + (showers[j] if j < len(showers)
                 and showers[j] is not None else 0))
        hourly.append((j, mm))
    total = round(sum(mm for _, mm in hourly), 1)
    wet_hours = [(j, mm) for j, mm in hourly if mm >= 0.1]
    last_j = wet_hours[-1][0] if wet_hours else None
    hours_since = (i - last_j) if last_j is not None else None
    last_rain_at = (times[last_j][11:16]
                    if last_j is not None and last_j < len(times) else None)
    # Drying half-life: warm and windy air dries pavement in a few
    # hours; cold, still air keeps it wet into the evening.
    half_life = 8.0
    if temp_c is not None:
        half_life -= max(0.0, temp_c - 12) / 4
        half_life += max(0.0, 5 - temp_c) / 3
    half_life -= min(3.0, (wind_kmh or 0) / 12)
    half_life = max(3.0, min(12.0, half_life))
    wetness = round(sum(mm * 0.5 ** ((i - j) / half_life)
                        for j, mm in hourly), 2)
    if wetness >= 2.0 or (total >= 5 and hours_since is not None
                          and hours_since <= 3):
        state = "puddles"
    elif wetness >= 0.8:
        state = "wet"
    elif wetness >= 0.25:
        state = "damp"
    else:
        state = "dry"
    facing = f"{round(az) % 360}° {COMPASS8[round(az / 45) % 8]}"
    if state in ("puddles", "wet") and score >= 60:
        reflection = "high"
    elif state in ("puddles", "wet", "damp") and score >= 40:
        reflection = "medium"
    elif state == "dry":
        reflection = "none"
    else:
        reflection = "low"
    facts = (f"{total:g} mm of rain/showers forecast from midnight to "
             f"the sunset hour"
             + (f", last of it around {last_rain_at} "
                f"({hours_since} h before sunset)"
                if last_rain_at else ", none of it today")
             + f"; drying half-life ≈ {half_life:.0f} h at "
               f"{temp_c if temp_c is not None else '—'}°C and "
               f"{round(wind_kmh or 0)} km/h wind")
    actions = []
    if state == "puddles":
        headline = ("💧 Puddles likely at sunset — the ground will "
                    "mirror the sky if you get low.")
        if score >= 40:
            actions.append({"icon": "🪞", "text": (
                f"Puddle-mirror shot: put the phone just above a puddle "
                f"facing {facing}, tap the reflected sky to expose for "
                f"it, and the sunset doubles itself for free.")})
        actions.append({"icon": "🚲", "text": (
            "Wet-road ride: painted lines, manhole covers and wet "
            "leaves are slippery — brake earlier, corner upright, "
            "expect spray without mudguards.")})
    elif state == "wet":
        headline = "💧 Ground still wet at sunset — reflections and slippery patches."
        if score >= 40:
            actions.append({"icon": "🪞", "text": (
                f"Wet pavement sheen: shoot low facing {facing} so the "
                f"damp ground catches the colour; a sheltered puddle "
                f"may still hold a mirror.")})
        actions.append({"icon": "🚲", "text": (
            "Damp surfaces brake longer than dry ones — ease off "
            "before junctions and painted markings.")})
    elif state == "damp":
        headline = "Ground mostly dried, damp in the shade — no mirror, minor slip risk."
        actions.append({"icon": "🍂", "text": (
            "Shaded corners and leaf litter may still be slick; the "
            "open road should be fine.")})
    else:
        headline = "Dry ground at sunset — no puddle reflections, grippy roads."
        if score >= 60:
            actions.append({"icon": "🌇", "text": (
                "No mirror tonight, so the foreground has to earn it: "
                "shoreline, reeds or your bike against the sky.")})
    return {"state": state, "reflection": reflection,
            "headline": headline, "detail": f"Why: {facts}.",
            "actions": actions, "rain_today_mm": total,
            "wetness_mm": wetness, "last_rain_at": last_rain_at,
            "hours_since_rain": hours_since,
            "drying_half_life_h": round(half_life, 1),
            "method": ("hourly rain/showers since midnight decayed by a "
                       "drying half-life (shorter when warm/windy); "
                       "puddles at wetness ≥ 2 mm-equivalent, wet ≥ 0.8, "
                       "damp ≥ 0.25 — forecast amounts, not a rain gauge")}

SNOW_CODES = {71, 73, 75, 77, 85, 86}       # WMO snow / snow grains / showers
FREEZING_CODES = {56, 57, 66, 67}           # freezing drizzle / rain

def snow_watch(h, di, i, score, az, storm_veto=False):
    """Snow turns the foreground into a reflector and the road into a rink.

    The sky score never sees the white stuff: fresh snow is the best
    sunset foreground there is (it catches pink light and bounces it
    into shadows), but it is also where a ride home goes wrong —
    slush near 0°C, then meltwater refreezing after dark into black
    ice exactly when the temperature crosses zero. Hourly snowfall,
    snow depth, temperature and the WMO code decide the state:
    falling / snow cover / patchy / refreeze risk / none. Exposure
    compensation is stated because meters underexpose snow into grey.
    Missing snowfall/depth data reports 'unknown', never assumed
    bare ground; the thunderstorm veto still leads."""
    fall = h.get("snowfall") or []
    depth = h.get("snow_depth") or []
    temps = h.get("temperature_2m") or []
    codes = h.get("weather_code") or []
    if not fall and not depth:
        return {"state": "unknown", "level": "unknown",
                "headline": "Snow check unavailable right now.",
                "detail": ("The forecast carried no snowfall or snow-"
                           "depth data, so I cannot tell whether the "
                           "ground is white — check the pavement "
                           "yourself before riding."),
                "actions": [], "fresh_today_cm": None,
                "depth_cm": None, "falling_cm_h": None,
                "refreeze": None, "exposure_ev": None,
                "method": "hourly snowfall/snow depth/temperature "
                          "from the same forecast"}
    start = di * 24
    def at(series, j):
        return series[j] if j < len(series) else None
    fresh = round(sum(at(fall, j) or 0 for j in range(start, i + 1)), 1)
    # Snow that fell this morning and melted by afternoon is not a
    # white foreground — cover/patchy judge the last 6 hours only.
    fresh_recent = round(sum(at(fall, j) or 0
                             for j in range(max(start, i - 5), i + 1)), 1)
    depth_m = at(depth, i)
    depth_cm = round(depth_m * 100, 1) if depth_m is not None else None
    falling = at(fall, i) or 0
    code = at(codes, i)
    falling_now = falling >= 0.1 or code in SNOW_CODES
    freezing_now = code in FREEZING_CODES
    today_temps = [at(temps, j) for j in range(start, i + 1)]
    today_temps = [t for t in today_temps if t is not None]
    evening_temps = [at(temps, j) for j in range(i, min(i + 4, len(temps)))]
    evening_temps = [t for t in evening_temps if t is not None]
    day_max = max(today_temps) if today_temps else None
    eve_min = min(evening_temps) if evening_temps else None
    temp_now = at(temps, i)
    # Melt-refreeze: a mild day wets the surface, a sub-zero evening
    # glazes it. Needs moisture to freeze — snow cover, fresh snow,
    # or freezing precipitation in the code.
    moisture = (depth_cm or 0) >= 0.5 or fresh >= 0.5 or freezing_now
    refreeze = bool(moisture and day_max is not None and day_max >= 1
                    and eve_min is not None and eve_min <= 0)
    if falling_now or freezing_now:
        state = "falling"
    elif (depth_cm or 0) >= 2 or fresh_recent >= 1:
        state = "cover"
    elif (depth_cm or 0) >= 0.3 or fresh_recent >= 0.3:
        state = "patchy"
    elif refreeze:
        state = "refreeze"
    else:
        state = "none"
    if storm_veto:
        level = "veto"
    elif freezing_now or falling >= 1 or (state == "cover" and refreeze) \
            or ((depth_cm or 0) >= 5 and temp_now is not None
                and -1 <= temp_now <= 1):
        level = "high"
    elif state in ("falling", "cover", "refreeze") or refreeze:
        level = "medium"
    elif state == "patchy":
        level = "low"
    else:
        level = "none"
    facing = f"{round(az) % 360}° {COMPASS8[round(az / 45) % 8]}"
    # Snow albedo fools the meter: the brighter/fresher the cover,
    # the more compensation white needs to stay white.
    if state in ("cover", "falling") and (fresh_recent >= 1 or (depth_cm or 0) >= 5):
        exposure_ev = 1.7
    elif state in ("cover", "falling", "patchy"):
        exposure_ev = 1.0
    else:
        exposure_ev = None
    facts = (f"{fresh:g} cm of snow forecast from midnight to the "
             f"sunset hour"
             + (f", {depth_cm:g} cm lying at sunset"
                if depth_cm is not None else "")
             + (f", still falling at ≈ {falling:g} cm/h"
                if falling_now and falling else "")
             + (f"; day peaked at {day_max:g}°C, evening falls to "
                f"{eve_min:g}°C" if day_max is not None
                and eve_min is not None else ""))
    actions = []
    if state == "falling":
        headline = ("❄️ Snow falling at sunset — backlit flakes and a "
                    "white foreground, slippery ride.")
        if score >= 40 and not storm_veto:
            actions.append({"icon": "📷", "text": (
                f"Shoot toward {facing} with a fast shutter "
                f"(1/500 s+) to freeze flakes against the glow, or "
                f"slow to 1/30 s for streaks; add +{exposure_ev:g} EV "
                f"so the snow stays white, not grey.")})
        actions.append({"icon": "🚲", "text": (
            "Falling snow hides ice and fills ruts: lower tyre "
            "pressure a touch, brake with both brakes gently, and "
            "expect the ride home to take longer.")})
    elif state == "cover":
        headline = ("❄️ Snow cover at sunset — the ground becomes a "
                    "reflector for the colour.")
        if score >= 40 and not storm_veto:
            actions.append({"icon": "📷", "text": (
                f"White foreground facing {facing}: add "
                f"+{exposure_ev:g} EV or the meter turns snow grey; "
                f"shadows on snow go blue while lit snow goes pink — "
                f"that contrast is the shot.")})
        actions.append({"icon": "🚲", "text": (
            "Packed snow polishes to ice at junctions and on slopes "
            "— corner upright, unclip early, walk the steep bits.")})
    elif state == "patchy":
        headline = "Patchy snow at sunset — white edges, icy patches in the shade."
        if score >= 40 and not storm_veto:
            actions.append({"icon": "📷", "text": (
                f"Patchy white still lifts the foreground: "
                f"+{exposure_ev:g} EV keeps it bright without "
                f"blowing the sky.")})
        actions.append({"icon": "🚲", "text": (
            "The dangerous bits are the ones that look wet: shaded "
            "patches and bridge decks freeze first.")})
    elif state == "refreeze":
        headline = ("🧊 Melt-refreeze tonight — today's meltwater "
                    "glazes over after dark.")
        actions.append({"icon": "🚲", "text": (
            "Black ice forms as the temperature crosses 0°C: ride "
            "home before it does if you can, otherwise assume every "
            "shiny patch is ice and brake in a straight line.")})
    else:
        headline = "No snow on the ground — bare foreground, normal grip."
    if refreeze and state in ("falling", "cover", "patchy"):
        actions.append({"icon": "🧊", "text": (
            "And after dark it refreezes: meltwater glazes as the "
            "temperature crosses 0°C, so the ride home is icier "
            "than the ride out.")})
    return {"state": state, "level": level, "headline": headline,
            "detail": f"Why: {facts}.", "actions": actions,
            "fresh_today_cm": fresh, "depth_cm": depth_cm,
            "falling_cm_h": round(falling, 2) if falling else 0,
            "freezing_precip": freezing_now, "refreeze": refreeze,
            "exposure_ev": exposure_ev,
            "method": ("hourly snowfall (cm) and snow depth from "
                       "midnight to sunset, temperature crossing 0°C "
                       "after a mild day for melt-refreeze; exposure "
                       "compensation for snow albedo — forecast "
                       "amounts, not a ruler in the garden")}


def barometer_watch(h, i, score, storm_veto=False):
    """The barometer: is tonight's sky arriving, leaving, or staying?

    The score reads cloud layers at the sunset hour, but not which way
    the weather system is travelling. Sea-level pressure tendency —
    the classic 3-hourly barometer reading, averaged over the 12 hours
    centred on sunset — says that: falling fast means a front is on
    its way (cloud canvas building, rain behind it), rising fast
    means clearing air behind a front (the clean western edge that
    makes horizon colour), steady-and-high means a settled pattern
    whose call should hold. The agent uses it for the decision the
    score alone cannot make: take tonight's sky now, or defer to a
    better one tomorrow. Missing pressure data reports 'unknown',
    never an assumed steady glass; the thunderstorm veto still wins."""
    series = h.get("pressure_msl") or []
    times = h.get("time") or []
    def at(j):
        return series[j] if 0 <= j < len(series) else None
    now = at(i)
    if now is None:
        return {"trend": "unknown", "level": "unknown",
                "headline": "Barometer unavailable right now.",
                "detail": ("The forecast carried no sea-level pressure "
                           "data, so I cannot tell whether tonight's "
                           "weather is arriving or leaving."),
                "actions": [], "pressure_hpa": None,
                "tendency_hpa_per_3h": None, "delta_12h_hpa": None,
                "regime": None, "points": [],
                "method": "hourly pressure_msl from the same forecast"}
    before, after = at(i - 6), at(i + 6)
    if before is not None and after is not None:
        delta_12h = after - before
        rate = delta_12h / 4  # per 3 hours, centred on sunset
    elif before is not None:
        delta_12h, rate = None, (now - before) / 2
    elif after is not None:
        delta_12h, rate = None, (after - now) / 2
    else:
        delta_12h, rate = None, 0.0
    if rate <= -1.5:
        trend = "falling_fast"
    elif rate <= -0.5:
        trend = "falling"
    elif rate >= 1.5:
        trend = "rising_fast"
    elif rate >= 0.5:
        trend = "rising"
    else:
        trend = "steady"
    regime = ("deep low" if now <= 990 else "low" if now <= 1000 else
              "high" if now >= 1025 else "fair" if now >= 1015 else
              "normal")
    level = ("notable" if trend in ("falling_fast", "rising_fast")
             else "some" if trend in ("falling", "rising") else "none")
    points = [{"offset_hours": j - i,
               "time": times[j][11:16] if j < len(times) else None,
               "hpa": round(at(j), 1)}
              for j in range(i - 12, i + 13, 3) if at(j) is not None]
    facts = (f"{now:.0f} hPa at sunset ({regime}), tendency "
             f"{rate:+.1f} hPa per 3 h"
             + (f", {delta_12h:+.0f} hPa across the 12 h centred on "
                f"sunset" if delta_12h is not None else ""))
    actions = []
    if trend == "falling_fast":
        if storm_veto:
            headline = ("📉 Barometer falling fast — the front behind "
                        "the storm veto is real; stay in.")
        elif score >= 60:
            headline = ("📉 Barometer falling fast — a front is on its "
                        "way, so tonight's sky is the one to take; "
                        "don't defer it to tomorrow.")
            actions.append({"icon": "🎒", "text": (
                "Pack the waterproof shell even if the rain chance "
                "looks low — falling pressure means the forecast can "
                "deteriorate faster than the hourly numbers suggest, "
                "and the ride home is the exposed leg.")})
        elif score >= 40:
            headline = ("📉 Barometer falling fast — change is coming; "
                        "cloud will likely build into the evening, so "
                        "the pre-sunset re-check matters more than "
                        "usual.")
        else:
            headline = ("📉 Barometer falling fast — unsettled air is "
                        "arriving; a flat sky tonight is unlikely to "
                        "rescue itself, and tomorrow starts worse.")
    elif trend == "rising_fast":
        if score >= 60:
            headline = ("📈 Barometer rising fast — clearing air behind "
                        "the front; the clean western edge is exactly "
                        "what horizon colour wants.")
        elif score >= 40:
            headline = ("📈 Barometer rising fast — skies are opening; "
                        "tonight may beat its score as cloud thins "
                        "from the west, and dawn patrol looks better "
                        "still.")
        else:
            headline = ("📈 Barometer rising fast — tonight is a write-"
                        "off, but clearing air means tomorrow (or dawn) "
                        "is the sky to save the ride for.")
    elif trend == "falling":
        headline = ("📉 Barometer easing down — unsettled air "
                    "approaching; treat tonight's call as perishable "
                    "and trust the re-check.")
    elif trend == "rising":
        headline = ("📈 Barometer climbing — settled air building; "
                    "tonight's call should hold or improve.")
    elif regime in ("high", "fair"):
        headline = (f"🧭 Barometer steady and {regime} — a settled "
                    f"pattern; tonight's call should hold.")
    elif regime in ("low", "deep low"):
        headline = (f"🧭 Barometer steady but {regime} — stuck in "
                    f"unsettled air; tonight's call is the best this "
                    f"pattern offers.")
    else:
        headline = ("🧭 Barometer steady — no front arriving or "
                    "leaving; tonight's call should hold.")
    if trend in ("falling_fast", "falling") and score >= 40 \
            and not storm_veto:
        actions.append({"icon": "⏰", "text": (
            "Falling pressure shortens the sky's shelf life: be framed "
            "by the start of the best window rather than gambling on "
            "a late peak.")})
    if trend in ("rising_fast", "rising") and score >= 40 \
            and not storm_veto:
        actions.append({"icon": "🌅", "text": (
            "Rising pressure clears from the west first — if low cloud "
            "still seals the horizon at arrival, give it ten minutes "
            "before giving up on the colour.")})
    return {"trend": trend, "level": level, "headline": headline,
            "detail": f"Why: {facts}.", "actions": actions,
            "pressure_hpa": round(now, 1),
            "tendency_hpa_per_3h": round(rate, 2),
            "delta_12h_hpa": (round(delta_12h, 1)
                              if delta_12h is not None else None),
            "regime": regime, "points": points,
            "method": ("sea-level pressure tendency per 3 h averaged "
                       "over the 12 h centred on sunset (≥1.5 hPa/3 h "
                       "is fast); a synoptic signal for whether to "
                       "take tonight's sky or defer, not a guarantee")}


def uv_watch(h, di, i, leave_dt, sunset_dt, score, storm_veto=False):
    """Sun-safety coach: golden hour is gentle, the ride out may not be.

    The score never sees ultraviolet. In summer the leave-by time can
    sit under a UV index of 6+ even though sunset itself is harmless,
    and anyone arriving early to claim a spot waits in that sun. The
    forecast now also fetches hourly UV (cloud-adjusted, plus the
    clear-sky value so cloud's shielding is stated, not hidden): the
    agent interpolates UV to the actual leave-by minute, names the
    day's peak, and works out when UV falls below the WHO protection
    threshold of 3 — the minute shade stops mattering. Missing UV
    data reports 'unknown', never an assumed safe sun; the
    thunderstorm veto still wins."""
    series = h.get("uv_index") or []
    clear = h.get("uv_index_clear_sky") or []
    times = h.get("time") or []

    def at(j, src=series):
        return src[j] if 0 <= j < len(src) else None

    def interp(dt):
        # Hourly UV is stamped on the hour; interpolate to the minute.
        base = di * 24 + dt.hour + dt.minute / 60
        j = int(base)
        a, b = at(j), at(j + 1)
        if a is None:
            return None
        if b is None:
            return a
        return a + (b - a) * (base - j)

    def category(uv):
        return ("low" if uv < 3 else "moderate" if uv < 6 else
                "high" if uv < 8 else "very high" if uv < 11
                else "extreme")

    leave_uv = interp(leave_dt)
    if leave_uv is None or at(i) is None:
        return {"level": "unknown",
                "headline": "UV unavailable right now.",
                "detail": ("The forecast carried no UV index, so I "
                           "cannot call the ride out sun-safe."),
                "actions": [], "leave_uv": None, "sunset_uv": None,
                "peak_uv": None, "peak_time": None, "safe_from": None,
                "points": [],
                "method": "hourly uv_index from the same forecast"}
    sunset_uv = interp(sunset_dt)
    day_vals = [(at(j), times[j][11:16]) for j in range(di * 24,
                min(di * 24 + 24, len(series))) if at(j) is not None]
    peak_uv, peak_time = max(day_vals) if day_vals else (None, None)
    # When does UV drop below 3 for good? Scan minute-steps from
    # leave-by to sunset on the interpolated curve.
    def first_safe(start):
        step = start
        while step <= sunset_dt:
            v = interp(step)
            if v is not None and v < 3:
                return step
            step += timedelta(minutes=5)
        return None

    safe_dt = None
    if peak_uv is not None and peak_uv >= 3 and peak_time:
        peak_dt = leave_dt.replace(hour=int(peak_time[:2]),
                                   minute=int(peak_time[3:5]))
        safe_dt = first_safe(peak_dt)
    if leave_uv >= 3 and (safe_dt is None or safe_dt < leave_dt):
        safe_dt = first_safe(leave_dt)
    safe_from = f"{safe_dt:%H:%M}" if safe_dt else None
    level = ("high" if leave_uv >= 6 else
             "moderate" if leave_uv >= 3 else "low")
    clear_leave = None
    j = di * 24 + leave_dt.hour
    if at(j, clear) is not None:
        clear_leave = at(j, clear)
    shield = ""
    if clear_leave and clear_leave >= 3 \
            and clear_leave > leave_uv + 0.5:
        shield = (f" Cloud is already shielding you — clear-sky UV "
                  f"would be {clear_leave:.0f} at leave-by.")
    facts = (f"UV {leave_uv:.1f} ({category(leave_uv)}) at leave-by "
             f"{leave_dt:%H:%M}, {sunset_uv:.1f} at sunset, day peak "
             f"{peak_uv:.0f} at {peak_time}." + shield)
    actions = []
    if storm_veto:
        headline = ("🧴 UV is not tonight's problem — the storm veto "
                    "is; stay in.")
    elif score < 40:
        headline = (f"🧴 No ride tonight, but the day still peaks at "
                    f"UV {peak_uv:.0f} ({peak_time}) — protection "
                    f"until {safe_from or 'sunset'} if you are out "
                    f"earlier." if peak_uv >= 3 else
                    "🧴 UV stays low all day — no sun protection "
                    "needed for a window glance.")
    elif level == "high":
        headline = (f"🧴 UV {leave_uv:.0f} ({category(leave_uv)}) "
                    f"when you leave — golden hour is gentle, the "
                    f"ride out is not. Protection until "
                    f"{safe_from or 'sunset'}.")
    elif level == "moderate":
        headline = (f"🧴 UV {leave_uv:.0f} (moderate) at leave-by — "
                    f"worth sunscreen for the ride and the wait; "
                    f"below the protection threshold from "
                    f"{safe_from or 'sunset'}.")
    else:
        headline = (f"🧴 UV already down to {leave_uv:.1f} at "
                    f"leave-by — no sun protection needed tonight"
                    + (f" (the day peaked at {peak_uv:.0f})."
                       if peak_uv >= 3 else "."))
    if level in ("high", "moderate") and score >= 40 \
            and not storm_veto:
        actions.append({"icon": "🧴", "text": (
            "SPF 30+ on face, neck and forearms before you leave — "
            "sweat and the ride strip it faster than the label "
            "admits; reapply if you arrive early and wait in sun.")})
        actions.append({"icon": "🧢", "text": (
            "A cap or sleeves beat shade-hunting at the spot: you "
            "chose that horizon for its open sky, which is exactly "
            "where there is no shade.")})
        if safe_from:
            actions.append({"icon": "🌤️", "text": (
                f"From {safe_from} UV falls below 3 — after that, "
                f"only the glare coach's sunglasses still matter.")})
    points = [{"time": times[j][11:16], "uv": round(at(j), 1),
               "is_leave_hour": j == di * 24 + leave_dt.hour}
              for j in range(max(di * 24, i - 6),
                             min(di * 24 + 24, i + 2))
              if at(j) is not None and j < len(times)]
    return {"level": level, "headline": headline,
            "detail": f"Why: {facts}", "actions": actions,
            "leave_uv": round(leave_uv, 1),
            "leave_category": category(leave_uv),
            "sunset_uv": round(sunset_uv, 1),
            "peak_uv": round(peak_uv, 1), "peak_time": peak_time,
            "safe_from": safe_from, "points": points,
            "method": ("hourly cloud-adjusted UV interpolated to the "
                       "leave-by minute; WHO bands (3+ protect, 6+ "
                       "high), clear-sky UV shown when cloud is "
                       "shielding you — a forecast, not a dosimeter")}


def thermal_watch(h, di, i, leave_dt, sunset_dt, home_dt, score,
                  ride_minutes=30, storm_veto=False):
    """Thermal coach: heat stress on the ride out, wind chill coming home.

    Feels-like is one number at sunset; the body lives through the whole
    trip. On a humid summer evening the leave-by minute can sit at a
    shade-WBGT where hard cycling needs a litre of water and electrolytes,
    even though golden hour itself feels gentle; on a winter night the
    ride home adds your own speed to the wind and exposed skin gets a
    frostbite clock. The agent interpolates temperature, humidity and
    wind to the actual leave / sunset / head-home minutes, estimates
    wet-bulb (Stull 2011) and shade-WBGT (0.7 wet-bulb + 0.3 air — sun
    on skin adds more, and the page says so), the Rothfusz heat index
    when hot and Environment Canada wind chill when cold, then sizes
    the bottle for the whole door-to-door exposure. Missing temperature
    or humidity reports 'unknown', never an assumed comfortable ride;
    the thunderstorm veto still wins."""
    temps = h.get("temperature_2m") or []
    rhs = h.get("relative_humidity_2m") or []
    winds = h.get("wind_speed_10m") or []
    feels = h.get("apparent_temperature") or []
    times = h.get("time") or []
    midnight = leave_dt.replace(hour=0, minute=0, second=0, microsecond=0)

    def interp(series, dt):
        if not series:
            return None
        base = di * 24 + (dt - midnight).total_seconds() / 3600
        j = int(math.floor(base))
        a = series[j] if 0 <= j < len(series) else None
        b = series[j + 1] if 0 <= j + 1 < len(series) else None
        if a is None:
            return None
        if b is None:
            return a
        return a + (b - a) * (base - j)

    def wet_bulb(t, rh):
        rh = max(1.0, min(100.0, rh))
        return (t * math.atan(0.151977 * math.sqrt(rh + 8.313659))
                + math.atan(t + rh) - math.atan(rh - 1.676331)
                + 0.00391838 * rh ** 1.5 * math.atan(0.023101 * rh)
                - 4.686035)

    def heat_index(t, rh):
        # Rothfusz regression (computed in °F, returned in °C).
        f, r = t * 9 / 5 + 32, max(0.0, min(100.0, rh))
        hi = (-42.379 + 2.04901523 * f + 10.14333127 * r
              - 0.22475541 * f * r - 0.00683783 * f * f
              - 0.05481717 * r * r + 0.00122874 * f * f * r
              + 0.00085282 * f * r * r - 0.00000199 * f * f * r * r)
        return (hi - 32) * 5 / 9

    def wind_chill(t, v_kmh):
        v = max(0.0, v_kmh) ** 0.16
        return 13.12 + 0.6215 * t - 11.37 * v + 0.3965 * t * v

    def snapshot(dt):
        t, rh = interp(temps, dt), interp(rhs, dt)
        if t is None or rh is None:
            return None
        wind = interp(winds, dt) or 0
        wb = wet_bulb(t, rh)
        return {"time": f"{dt:%H:%M}", "temp_c": round(t, 1),
                "rh_pct": round(rh), "wind_kmh": round(wind),
                "feels_c": (round(interp(feels, dt), 1)
                            if interp(feels, dt) is not None else None),
                "wet_bulb_c": round(wb, 1),
                "wbgt_shade_c": round(0.7 * wb + 0.3 * t, 1),
                "heat_index_c": (round(heat_index(t, rh), 1)
                                 if t >= 27 else None),
                # Your own riding speed is wind on skin: add a modest
                # 15 km/h to the forecast wind for the moving legs.
                "wind_chill_c": (round(wind_chill(t, wind + 15), 1)
                                 if t <= 10 else None)}

    leave_s, sunset_s, home_s = (snapshot(leave_dt), snapshot(sunset_dt),
                                 snapshot(home_dt))
    if leave_s is None or sunset_s is None:
        return {"level": "unknown", "kind": "unknown",
                "headline": "🌡️ Thermal load unavailable right now.",
                "detail": ("The forecast carried no temperature/humidity, "
                           "so I cannot call the ride thermally safe."),
                "actions": [], "leave": None, "sunset": None,
                "home": None, "water_ml": None, "points": [],
                "method": "hourly temperature + humidity from the same forecast"}
    home_s = home_s or sunset_s
    wbgt = max(leave_s["wbgt_shade_c"], sunset_s["wbgt_shade_c"])
    hi = max([x["heat_index_c"] for x in (leave_s, sunset_s)
              if x["heat_index_c"] is not None], default=None)
    wc = min([x["wind_chill_c"] for x in (sunset_s, home_s)
              if x["wind_chill_c"] is not None], default=None)
    if wbgt >= 28 or (hi is not None and hi >= 38):
        level, kind = "high", "heat"
    elif wbgt >= 25 or (hi is not None and hi >= 32):
        level, kind = "moderate", "heat"
    elif wc is not None and wc <= -28:
        level, kind = "high", "cold"
    elif wc is not None and wc <= -10:
        level, kind = "moderate", "cold"
    else:
        level, kind = "low", "comfortable"
    # Door-to-door exposure: ride out + waiting/viewing + ride home.
    exposure_min = 2 * ride_minutes + 45
    # Sweat while cycling moderately, rising steeply with WBGT; size the
    # bottle to the trip, rounded up to a real bottle step.
    sweat_l_h = min(1.0, 0.4 + max(0.0, wbgt - 20) * 0.07)
    # Sweating is mostly the moving legs; the wait at the spot is gentler.
    sweat_min = 2 * ride_minutes + 20
    water_ml = int(math.ceil(sweat_l_h * sweat_min / 60 * 1000 / 250) * 250)
    frostbite = None
    if wc is not None:
        frostbite = ("under 5 min" if wc <= -48 else "5–10 min"
                     if wc <= -40 else "10–30 min" if wc <= -28
                     else "over 30 min" if wc <= -18 else None)
    facts = (f"leave {leave_s['time']}: {leave_s['temp_c']}°C, "
             f"{leave_s['rh_pct']}% humidity, shade-WBGT "
             f"{leave_s['wbgt_shade_c']}°C"
             + (f", heat index {leave_s['heat_index_c']}°C"
                if leave_s["heat_index_c"] is not None else "")
             + f"; sunset {sunset_s['temp_c']}°C; head home "
             f"{home_s['time']}: {home_s['temp_c']}°C"
             + (f", wind chill on the moving bike {home_s['wind_chill_c']}°C"
                if home_s["wind_chill_c"] is not None else "")
             + ". Sun on skin adds to shade-WBGT.")
    actions = []
    if storm_veto:
        headline = ("🌡️ Heat and cold are not tonight's problem — the "
                    "storm veto is; stay in.")
    elif score < 40:
        headline = (f"🌡️ No ride tonight; for anyone out earlier, "
                    f"shade-WBGT peaks around {wbgt}°C near sunset"
                    + (f" and wind chill reaches {wc}°C after dark."
                       if wc is not None and wc <= -10 else "."))
    elif kind == "heat" and level == "high":
        headline = (f"🌡️ Heat stress high on the ride out: shade-WBGT "
                    f"{wbgt}°C"
                    + (f", heat index {hi}°C" if hi is not None else "")
                    + f" — carry ≈{water_ml} ml and ease the pace; "
                    "golden hour cools, the ride there does not.")
    elif kind == "heat":
        headline = (f"🌡️ Warm work getting there: shade-WBGT {wbgt}°C "
                    f"at leave-by — ≈{water_ml} ml covers the whole "
                    "door-to-door trip.")
    elif kind == "cold" and level == "high":
        headline = (f"🥶 Wind chill {wc}°C on the ride home — exposed "
                    f"skin risks frostbite in {frostbite}; cover "
                    "everything, no bare fingers on the brakes.")
    elif kind == "cold":
        headline = (f"🥶 Wind chill {wc}°C once you are moving after "
                    "dark — the standing-still sunset feels warmer "
                    "than the ride home will.")
    else:
        headline = (f"🌡️ Thermally comfortable tonight: shade-WBGT "
                    f"{wbgt}°C at leave-by"
                    + (f", wind chill {wc}°C coming home" if wc is not None
                       else "")
                    + " — dress for standing still, not for the ride.")
    if score >= 40 and not storm_veto:
        if kind == "heat" and level in ("high", "moderate"):
            actions.append({"icon": "💧", "text": (
                f"Drink before you leave and carry ≈{water_ml} ml for "
                f"the ≈{exposure_min} min door to door"
                + ("; add electrolytes — over an hour of sweating "
                   "costs salt, not just water." if exposure_min >= 75
                   else "."))})
            actions.append({"icon": "🧊", "text": (
                "Freeze half the bottle tonight: it thaws on the ride "
                "out and is still cold while you wait at the spot.")})
            if level == "high":
                actions.append({"icon": "🐢", "text": (
                    "Ride out easy and arrive a few minutes later rather "
                    "than hard and early — heat illness builds on the "
                    "climb, not at the viewpoint. Dizziness or nausea "
                    "means stop in shade, not push on.")})
        elif kind == "cold" and level in ("high", "moderate"):
            actions.append({"icon": "🧤", "text": (
                "Mittens over gloves and a windproof outer layer: your "
                "own 15 km/h is part of the wind chill, and cold "
                "fingers brake late.")})
            actions.append({"icon": "🧣", "text": (
                "Cover ears, neck and cheeks for the ride home"
                + (f" — frostbite clock on bare skin is {frostbite}."
                   if frostbite else ".")
                + " Add the layer before you leave the spot, not when "
                "you are already cold.")})
    points = [{"time": times[j][11:16],
               "feels_c": round(feels[j], 1),
               "is_leave_hour": j == di * 24 + leave_dt.hour}
              for j in range(max(di * 24, i - 6),
                             min(di * 24 + 24, i + 3))
              if j < len(times) and j < len(feels)
              and feels[j] is not None]
    return {"level": level, "kind": kind, "headline": headline,
            "detail": f"Why: {facts}", "actions": actions,
            "leave": leave_s, "sunset": sunset_s, "home": home_s,
            "wbgt_shade_c": wbgt, "heat_index_c": hi,
            "wind_chill_c": wc, "frostbite": frostbite,
            "water_ml": water_ml if kind == "heat" else None,
            "exposure_minutes": exposure_min, "points": points,
            "method": ("temperature/humidity/wind interpolated to the "
                       "leave, sunset and head-home minutes; wet-bulb "
                       "(Stull), shade-WBGT 0.7·wet-bulb + 0.3·air, "
                       "Rothfusz heat index, Environment Canada wind "
                       "chill including riding speed — estimates, "
                       "not a medical device")}


def daylight_watch(w, di, d, lat, sunrise_dt, sunset_dt, twilight):
    """The season behind tonight: how much daylight, and where it is going.

    A sunset time alone hides the trend a regular watcher lives by —
    evenings gaining a minute a day after the winter solstice, losing
    two a day toward autumn, or standing still at the solstice itself
    while the sunset clock still drifts from the equation of time.
    Day length and solar noon come straight from the forecast sunrise
    and sunset; the daily change is computed from solar geometry for
    yesterday/today/tomorrow (so day 0 of the forecast still gets a
    trend), and the sunset drift is read from the forecast's own
    7-day sunset times — the number that decides whether next week's
    leave-by moves. Season markers use approximate solstice/equinox
    dates and are labelled as such; nothing here needs another API
    call, and a polar day/night geometry reports honestly instead of
    inventing a trend."""
    def geom_day_minutes(day):
        decl = math.radians(-23.44 * math.cos(
            math.radians(360 / 365 * (day.timetuple().tm_yday + 10))))
        phi = math.radians(max(-89.0, min(89.0, lat)))
        cos_h = ((math.sin(math.radians(-0.833))
                  - math.sin(phi) * math.sin(decl))
                 / max(1e-6, math.cos(phi) * math.cos(decl)))
        if cos_h < -1:
            return 24 * 60.0  # polar day
        if cos_h > 1:
            return 0.0        # polar night
        return 2 * math.degrees(math.acos(cos_h)) / 15 * 60
    day_minutes = (sunset_dt - sunrise_dt).total_seconds() / 60
    if day_minutes <= 0 or day_minutes >= 24 * 60:
        return {"level": "polar", "day_length_minutes": round(day_minutes),
                "headline": ("Polar day or night — the sun does not cross "
                             "the horizon on a normal schedule here, so "
                             "there is no ordinary golden hour to coach."),
                "detail": "Why: forecast sunrise/sunset span the whole day "
                          "or none of it.",
                "actions": [],
                "method": "forecast sunrise/sunset span"}
    change = (geom_day_minutes(d + timedelta(days=1))
              - geom_day_minutes(d - timedelta(days=1))) / 2
    sunsets = []
    for raw in (w.get("daily") or {}).get("sunset") or []:
        try:
            sunsets.append(datetime.fromisoformat(raw))
        except (TypeError, ValueError):
            sunsets.append(None)
    drift = None
    if di + 1 < len(sunsets) and sunsets[di] and sunsets[di + 1]:
        drift = ((sunsets[di + 1] - sunsets[di]).total_seconds() / 60
                 - 24 * 60)
    elif di > 0 and sunsets[di] and sunsets[di - 1]:
        drift = ((sunsets[di] - sunsets[di - 1]).total_seconds() / 60
                 - 24 * 60)
    week_drift = None
    last = min(len(sunsets) - 1, di + 6)
    if last > di and sunsets[di] and sunsets[last]:
        week_drift = round(((sunsets[last] - sunsets[di]).total_seconds()
                            / 60 - 24 * 60 * (last - di)))
    noon = sunrise_dt + (sunset_dt - sunrise_dt) / 2
    golden = next((x for x in twilight["phases"]
                   if x["key"] == "golden_start"), {})
    civil = next((x for x in twilight["phases"]
                  if x["key"] == "civil_dusk"), {})
    golden_span = None
    if golden.get("minutes_from_sunset") is not None \
            and civil.get("minutes_from_sunset") is not None:
        golden_span = (civil["minutes_from_sunset"]
                       - golden["minutes_from_sunset"])
    markers = [("March equinox", (3, 20)), ("June solstice", (6, 21)),
               ("September equinox", (9, 22)),
               ("December solstice", (12, 21))]
    upcoming = []
    for name, (m, dd) in markers:
        for year in (d.year, d.year + 1):
            cand = date(year, m, dd)
            if cand >= d:
                upcoming.append(((cand - d).days, name, cand))
                break
    days_to, marker_name, marker_date = min(upcoming)
    length_label = f"{int(day_minutes // 60)}h {int(round(day_minutes % 60)):02d}m"
    if abs(change) < 0.25:
        level = "standstill"
        near_solstice = ("solstice" in marker_name and days_to <= 12) or \
            any(abs((d - date(y, m, dd)).days) <= 12
                for y in (d.year - 1, d.year, d.year + 1)
                for m, dd in ((6, 21), (12, 21)))
        trend = ("almost standing still — the solstice standstill, when "
                 "day length barely moves even though the sunset clock "
                 "still drifts" if near_solstice else
                 "almost standing still — day length barely moves here "
                 "right now, even though the sunset clock can still drift")
    elif change > 0:
        level = "growing"
        trend = f"growing by ≈{abs(change):.1f} min a day"
    else:
        level = "shrinking"
        trend = f"shrinking by ≈{abs(change):.1f} min a day"
    drift_note = ""
    if drift is not None and abs(drift) >= 0.4:
        drift_note = (f" Sunset itself drifts "
                      f"{'later' if drift > 0 else 'earlier'} by "
                      f"≈{abs(drift):.0f} min a day")
        if week_drift:
            drift_note += (f" — in {last - di} days leave "
                           f"≈{abs(week_drift)} min "
                           f"{'later' if week_drift > 0 else 'earlier'} "
                           f"than tonight for the same light.")
        else:
            drift_note += "."
    elif drift is not None:
        drift_note = " Sunset time is barely moving day to day."
    headline = (f"☀️ {length_label} of daylight today, {trend}."
                + drift_note)
    detail = (f"Why: sunrise {sunrise_dt:%H:%M}, solar noon "
              f"≈{noon:%H:%M}, sunset {sunset_dt:%H:%M}"
              + (f"; golden hour through blue hour spans "
                 f"≈{golden_span} min tonight" if golden_span else "")
              + f"; next season marker is the {marker_name} "
                f"(≈{marker_date:%b %-d}, "
                + ("today" if days_to == 0 else f"{days_to} days away")
                + ").")
    actions = []
    if week_drift and abs(week_drift) >= 4:
        actions.append({"icon": "🗓️", "text": (
            f"Planning a repeat trip next week? Shift leave-by "
            f"≈{abs(week_drift)} min "
            f"{'later' if week_drift > 0 else 'earlier'} — the light "
            f"moves even when the routine doesn't.")})
    if level == "growing" and day_minutes < 11 * 60:
        actions.append({"icon": "🌱", "text": (
            "Short days, lengthening evenings: the after-work golden "
            "hour comes back a little earlier every week from here.")})
    elif level == "shrinking" and day_minutes > 13 * 60:
        actions.append({"icon": "🍂", "text": (
            "Long days, shortening evenings: enjoy the late sunsets "
            "while they last — leave-by creeps earlier from here.")})
    return {"level": level, "day_length_minutes": round(day_minutes),
            "day_length_label": length_label,
            "change_minutes_per_day": round(change, 2),
            "sunset_drift_minutes_per_day": (round(drift, 1)
                                             if drift is not None else None),
            "week_sunset_drift_minutes": week_drift,
            "solar_noon": f"{noon:%H:%M}",
            "golden_span_minutes": golden_span,
            "next_marker": marker_name,
            "next_marker_date": marker_date.isoformat(),
            "days_to_marker": days_to,
            "headline": headline, "detail": detail, "actions": actions,
            "method": ("day length and solar noon from forecast sunrise/"
                       "sunset, daily change from solar geometry, sunset "
                       "drift from the forecast's own 7-day sunsets; "
                       "solstice/equinox dates are approximate")}


def optical_watch(sunset_dt, az, low, mid, high, visibility_km, score,
                  twilight=None, storm_veto=False):
    """The other sky: optical phenomena the sunset score never sees.

    Everyone faces the sunset; the agent also watches what the same
    forecast implies elsewhere in the sky. Opposite the sun, Earth's
    shadow rises as a blue-grey band with the pink Belt of Venus above
    it — it needs a clear antisolar horizon and clean air, and peaks
    minutes after sunset. Thin high cloud (ice crystals) can draw a
    sun pillar above the setting sun and, less often, sundogs 22°
    either side of it. Broken low/mid cloud lets crepuscular rays fan
    through the gaps. Each chance is a transparent heuristic from the
    forecast cloud layers and visibility, capped well below certainty
    because crystal shape and exact cloud placement are exactly what a
    forecast cannot see. The forecast has no direction, so the same
    layers stand in for both horizons — stated, not hidden. A
    stay-home evening can still earn the Belt from a window; the
    thunderstorm veto still wins."""
    vis = max(0.0, visibility_km)
    vis_factor = max(0.2, min(1.0, vis / 15))
    clear_low = 1 - low / 100
    # Belt of Venus: antisolar horizon clear, air clean; a little high
    # cloud can take the pink, a sealed mid layer kills the band.
    belt = round(min(90, 100 * clear_low ** 1.3 * vis_factor
                     * (1 - 0.45 * mid / 100)
                     * (1 - 0.25 * max(0, high - 60) / 100)))
    # Sun pillar: thin cirrus is the canvas — too little, no crystals;
    # too much, no sun. Needs the disc visible near the horizon.
    cirrus = (high / 35 if high <= 35
              else max(0.0, 1 - (high - 35) / 65))
    pillar = round(min(75, 100 * cirrus * clear_low ** 1.2 * vis_factor
                       * (1 - 0.3 * mid / 100)))
    # Sundogs: same ice, stricter geometry — rarer, capped lower.
    sundog = round(min(45, 0.6 * pillar + 10 * cirrus * clear_low))
    # Crepuscular rays: broken cloud is the ingredient — a sealed lid
    # and a clear sky both give nothing to fan through.
    broken = max(0.0, 1 - abs(max(low, mid) - 50) / 50)
    rays = round(min(80, 100 * broken * (0.35 + 0.65 * clear_low)
                     * vis_factor))
    anti = (az + 180) % 360
    blue = (twilight or {}).get("blue_hour_minutes")
    # The Belt peaks while the sun is ~1–4° down: scale the window by
    # how fast twilight runs here tonight, fall back to mid-latitude.
    belt_start = sunset_dt + timedelta(
        minutes=max(3, round(blue * 0.18)) if blue else 6)
    belt_end = sunset_dt + timedelta(
        minutes=max(10, round(blue * 0.55)) if blue else 22)
    phenomena = [
        {"key": "belt_of_venus", "name": "Belt of Venus + Earth's shadow",
         "icon": "🎀", "chance_pct": belt,
         "look_degrees": anti,
         "look_compass": COMPASS8[round(anti / 45) % 8],
         "window": f"{belt_start:%H:%M}–{belt_end:%H:%M}",
         "note": ("pink band above a rising blue-grey shadow, opposite "
                  "the sunset — best with a clear horizon that way")},
        {"key": "sun_pillar", "name": "Sun pillar", "icon": "🕯️",
         "chance_pct": pillar, "look_degrees": az,
         "look_compass": COMPASS8[round(az / 45) % 8],
         "window": f"{sunset_dt - timedelta(minutes=10):%H:%M}–"
                   f"{sunset_dt + timedelta(minutes=12):%H:%M}",
         "note": ("a vertical shaft of light above the setting sun, "
                  "reflected off flat ice crystals in thin high cloud")},
        {"key": "crepuscular_rays", "name": "Crepuscular rays",
         "icon": "🌤️", "chance_pct": rays, "look_degrees": az,
         "look_compass": COMPASS8[round(az / 45) % 8],
         "window": f"{sunset_dt - timedelta(minutes=25):%H:%M}–"
                   f"{sunset_dt:%H:%M}",
         "note": ("sunbeams fanning through gaps in broken cloud — "
                  "they converge on the sun, so frame wide")},
        {"key": "sundogs", "name": "Sundogs", "icon": "🐕",
         "chance_pct": sundog, "look_degrees": az,
         "look_compass": COMPASS8[round(az / 45) % 8],
         "window": f"{sunset_dt - timedelta(minutes=30):%H:%M}–"
                   f"{sunset_dt:%H:%M}",
         "note": ("bright spots ~22° either side of the sun at its own "
                  "height — stretch a hand-span left and right of it")},
    ]
    best = max(phenomena, key=lambda p: p["chance_pct"])
    chance = best["chance_pct"]
    level = ("promising" if chance >= 55 else
             "possible" if chance >= 35 else
             "watch" if chance >= 20 else "quiet")
    facts = (f"low {low}% / mid {mid}% / high {high}% cloud, visibility "
             f"{vis:.0f} km; chances — "
             + ", ".join(f"{p['name'].split(' +')[0]} {p['chance_pct']}%"
                         for p in phenomena))
    if storm_veto and level in ("promising", "possible"):
        headline = (f"🎀 {best['name']} might show, but the thunderstorm "
                    f"veto wins — optical phenomena from indoors only.")
    elif level == "promising":
        headline = (f"{best['icon']} {best['name']} promising "
                    f"(≈{chance}%): face {best['look_degrees']}° "
                    f"{best['look_compass']} {best['window']} — "
                    f"{best['note']}.")
    elif level == "possible":
        headline = (f"{best['icon']} {best['name']} possible "
                    f"(≈{chance}%): worth a look {best['window']} facing "
                    f"{best['look_degrees']}° {best['look_compass']}.")
    elif level == "watch":
        headline = (f"{best['icon']} Optical sky quiet-ish; the best bet "
                    f"is {best['name'].lower()} at ≈{chance}% "
                    f"({best['window']}).")
    else:
        headline = ("🎀 No optical bonus expected tonight — cloud or "
                    "haze closes both horizons; the sunset itself is "
                    "the show.")
    actions = []
    if level in ("promising", "possible") and not storm_veto:
        belt_p = phenomena[0]
        if belt_p["chance_pct"] >= 35:
            actions.append({"icon": "🎀", "text": (
                f"Turn your back on the sunset {belt_p['window']} and "
                f"face {anti}° {belt_p['look_compass']}: Earth's shadow "
                f"(blue-grey) rises from that horizon with the pink Belt "
                f"of Venus above it — a panorama there beats another "
                f"sunset frame.")})
        if best["key"] != "belt_of_venus":
            actions.append({"icon": best["icon"], "text": (
                f"{best['name']} {best['window']} facing "
                f"{best['look_degrees']}° {best['look_compass']}: "
                f"{best['note']}; underexpose ~1 EV so the structure "
                f"survives.")})
        actions.append({"icon": "🕶️", "text": (
            "Never stare at the disc itself hunting pillars or sundogs "
            "— block it with a building edge or your thumb and scan "
            "around it.")})
    return {"level": level, "best": best["key"],
            "best_name": best["name"], "chance_pct": chance,
            "phenomena": phenomena,
            "antisolar_degrees": anti,
            "antisolar_compass": COMPASS8[round(anti / 45) % 8],
            "belt_window": phenomena[0]["window"],
            "headline": headline, "detail": f"Why: {facts}.",
            "actions": actions,
            "method": ("transparent heuristics from the same forecast: "
                       "Belt of Venus from antisolar-horizon clarity and "
                       "visibility, pillar/sundogs from thin high (ice) "
                       "cloud, rays from broken cloud; capped below "
                       "certainty, and the forecast's layers stand in "
                       "for both horizons since it has no direction")}


def sun_disc_watch(d, lat, sunset_dt, az, low, mid, high, visibility_km,
                   score, aqi_value=None, storm_veto=False):
    """The disc itself: contact times and the green-flash lottery.

    "Sunset 17:08" hides the best two minutes of the evening. The
    forecast sunset is the moment the sun's upper limb vanishes —
    centre 0.833° below the geometric horizon, because refraction
    lifts the disc by ~34 arcminutes (about its own width) and the
    semidiameter adds 16 more. From the same hour-angle geometry as
    the twilight timeline the agent times the whole sinking: one
    disc-height clear, lower limb touching, half sunk, last sliver —
    to the second, anchored on the forecast sunset minute (±30 s).
    How long the disc takes to sink is latitude's signature: ~2 min
    at the equator, far longer where the sun sets at a shallow angle.
    The green flash — a 1–2 second green rim on the last sliver,
    refracted apart like a prism — needs a knife-edge horizon, no
    low cloud in the way and clean air, so its chance is a capped
    heuristic from low cloud, visibility and haze; a temperature
    inversion, which forecasts cannot see, does the rest. Degenerate
    polar geometry reports 'unknown', never invented contacts, and
    the thunderstorm veto still wins."""
    doy = d.timetuple().tm_yday
    # Apparent diameter breathes with Earth-Sun distance (perihelion
    # early January): ~0.542° then, ~0.524° at aphelion.
    diameter = 0.533 * (1 + 0.0167 * math.cos(
        math.radians(360 / 365 * (doy - 3))))
    decl = math.radians(-23.44 * math.cos(
        math.radians(360 / 365 * (doy + 10))))
    phi = math.radians(max(-89.0, min(89.0, lat)))
    def hour_angle(alt_deg):
        cos_h = ((math.sin(math.radians(alt_deg))
                  - math.sin(phi) * math.sin(decl))
                 / max(1e-6, math.cos(phi) * math.cos(decl)))
        if cos_h < -1 or cos_h > 1:
            return None
        return math.degrees(math.acos(cos_h))
    base = hour_angle(-0.833)
    def at_alt(alt_deg):
        h = hour_angle(alt_deg)
        if h is None or base is None:
            return None
        return sunset_dt + timedelta(seconds=(h - base) / 15 * 3600)
    specs = [
        ("clear", "One disc-height clear of the horizon", "🌞",
         -0.833 + 2 * diameter,
         "last moment the whole disc floats free — frame up by now"),
        ("first_contact", "Lower limb touches the horizon", "🌅",
         -0.833 + diameter,
         "the sinking starts; refraction squashes the disc into an oval"),
        ("half_sunk", "Half sunk", "🌓", -0.833 + diameter / 2,
         "centre on the horizon line"),
        ("last_sliver", "Last sliver — sunset", "🟢", -0.833,
         "upper limb vanishes; the green flash, if any, is now"),
    ]
    contacts = []
    for key, label, icon, alt, note in specs:
        t = at_alt(alt)
        if t is None:
            contacts = []
            break
        contacts.append({"key": key, "label": label, "icon": icon,
                         "time": f"{t:%H:%M:%S}",
                         "seconds_from_sunset": round(
                             (t - sunset_dt).total_seconds()),
                         "note": note})
    if not contacts:
        return {"level": "unknown", "green_flash_chance_pct": 0,
                "contacts": [], "first_contact": None,
                "last_sliver": None, "sink_seconds": None,
                "headline": ("🟢 Sun-disc timing unknown tonight — at "
                             "this latitude and date the sun does not "
                             "set cleanly, so there are no honest "
                             "contact times to give."),
                "detail": "Why: degenerate solar geometry for the date.",
                "actions": [],
                "method": ("hour-angle geometry anchored on the "
                           "forecast sunset; a phase the sun never "
                           "reaches is reported, never invented")}
    first = at_alt(-0.833 + diameter)
    last = sunset_dt
    sink_seconds = round((last - first).total_seconds())
    # Without air the upper limb would vanish with the centre only a
    # semidiameter down: refraction buys this many extra minutes.
    no_air = at_alt(-diameter / 2)
    refraction_minutes = (round((last - no_air).total_seconds() / 60, 1)
                          if no_air else None)
    vis = max(0.0, visibility_km)
    vis_factor = max(0.1, min(1.0, vis / 25))
    haze = (1.0 if aqi_value is None or aqi_value <= 50
            else max(0.35, 1 - (aqi_value - 50) / 200))
    chance = round(min(30, 32 * (1 - low / 100) ** 3 * vis_factor
                       * haze * (1 - 0.5 * mid / 100)
                       * (1 - 0.15 * high / 100)))
    if low >= 50:
        chance = min(chance, 2)
    level = ("promising" if chance >= 18 else
             "possible" if chance >= 9 else
             "watch" if chance >= 4 else "unlikely")
    compass = COMPASS8[round(az / 45) % 8]
    sink_label = (f"{sink_seconds // 60} min {sink_seconds % 60:02d} s"
                  if sink_seconds >= 60 else f"{sink_seconds} s")
    if storm_veto and level in ("promising", "possible"):
        headline = (f"🟢 The disc might flash green at "
                    f"{contacts[-1]['time']}, but the thunderstorm "
                    f"veto wins — no horizon-watching outdoors tonight.")
    elif level == "promising":
        headline = (f"🟢 Green-flash chance ≈{chance}%: the disc "
                    f"touches the horizon at {contacts[1]['time']} "
                    f"facing {az}° {compass} and takes {sink_label} "
                    f"to sink — watch the last sliver at "
                    f"{contacts[-1]['time']} for a 1–2 second green rim.")
    elif level == "possible":
        headline = (f"🟢 Green flash possible (≈{chance}%): disc "
                    f"contact {contacts[1]['time']}, last sliver "
                    f"{contacts[-1]['time']} facing {az}° {compass} — "
                    f"worth rolling video through the sinking.")
    elif low >= 50:
        headline = (f"☁️ The disc itself will likely be swallowed by "
                    f"low cloud ({low}%) before it reaches the "
                    f"horizon — tonight's colour is in the cloud, "
                    f"not the contact times ({contacts[1]['time']}–"
                    f"{contacts[-1]['time']} behind the lid).")
    elif level == "watch":
        headline = (f"🟢 Green flash unlikely but not impossible "
                    f"(≈{chance}%): if the horizon stays clear, the "
                    f"disc sinks {contacts[1]['time']}–"
                    f"{contacts[-1]['time']} facing {az}° {compass}.")
    else:
        headline = (f"🌅 Disc contact {contacts[1]['time']}, last "
                    f"sliver {contacts[-1]['time']} — but haze or "
                    f"cloud makes a green flash a long shot tonight "
                    f"(≈{chance}%).")
    actions = []
    if level in ("promising", "possible") and not storm_veto:
        actions.append({"icon": "🎥", "text": (
            f"Start video or burst at {contacts[1]['time']} and keep "
            f"rolling 30 seconds past {contacts[-1]['time']}: the "
            f"flash lasts 1–2 seconds and nobody's reflexes catch it "
            f"on a single frame.")})
        actions.append({"icon": "🟢", "text": (
            "Watch the last sliver on your phone screen, not with "
            "naked eyes, and never through a telephoto without a "
            "solar filter — the green rim is the prize, not a "
            "staring contest.")})
        actions.append({"icon": "🌊", "text": (
            f"It needs a knife-edge horizon facing {az}° {compass} — "
            f"open water, a roofline, a ridge. Trees or buildings in "
            f"the last degree kill it; a few metres of height helps "
            f"more than any setting.")})
    elif low >= 50 and not storm_veto:
        actions.append({"icon": "☁️", "text": (
            "Skip the disc hunt: frame the cloud edge the light "
            "leaks under instead, and be ready for a brief gap.")})
    detail = (f"Why: disc {diameter:.3f}° across tonight, sinking "
              f"over {sink_label} at this latitude; low {low}% / "
              f"mid {mid}% / high {high}% cloud, visibility "
              f"{vis:.0f} km"
              + (f", US AQI {aqi_value}" if aqi_value is not None
                 else "")
              + (f"; refraction lifts the disc by about its own "
                 f"width, buying ≈{refraction_minutes} extra minutes "
                 f"of sunset" if refraction_minutes else "")
              + ".")
    return {"level": level, "green_flash_chance_pct": chance,
            "contacts": contacts,
            "first_contact": contacts[1]["time"],
            "half_sunk": contacts[2]["time"],
            "last_sliver": contacts[3]["time"],
            "sink_seconds": sink_seconds,
            "disc_diameter_deg": round(diameter, 3),
            "refraction_extra_minutes": refraction_minutes,
            "headline": headline, "detail": detail,
            "actions": actions,
            "method": ("contact times from hour-angle geometry "
                       "anchored on the forecast sunset minute "
                       "(±30 s), disc diameter from the Earth–Sun "
                       "distance; green-flash chance is a capped "
                       "heuristic from low cloud, visibility and "
                       "haze — the temperature inversion that "
                       "actually bends the light is invisible to "
                       "the forecast")}

# JPL approximate Keplerian elements (valid 1800-2050): a (AU), e,
# inclination, mean longitude, longitude of perihelion, longitude of
# ascending node (degrees), then rates per Julian century.
_PLANET_ELEMENTS = {
    "Mercury": (0.38709927, 0.20563593, 7.00497902, 252.25032350,
                77.45779628, 48.33076593, 0.00000037, 0.00001906,
                -0.00594749, 149472.67411175, 0.16047689, -0.12534081),
    "Venus": (0.72333566, 0.00677672, 3.39467605, 181.97909950,
              131.60246718, 76.67984255, 0.00000390, -0.00004107,
              -0.00078890, 58517.81538729, 0.00268329, -0.27769418),
    "Earth": (1.00000261, 0.01671123, -0.00001531, 100.46457166,
              102.93768193, 0.0, 0.00000562, -0.00004392,
              -0.01294668, 35999.37244981, 0.32327364, 0.0),
    "Mars": (1.52371034, 0.09339410, 1.84969142, -4.55343205,
             -23.94362959, 49.55953891, 0.00001847, 0.00007882,
             -0.00813131, 19140.30268499, 0.44441088, -0.29257343),
    "Jupiter": (5.20288700, 0.04838624, 1.30439695, 34.39644051,
                14.72847983, 100.47390909, -0.00011607, -0.00013253,
                -0.00183714, 3034.74612775, 0.21252668, 0.20469106),
    "Saturn": (9.53667594, 0.05386179, 2.48599187, 49.95424423,
               92.59887831, 113.66242448, -0.00125060, -0.00050991,
               0.00193609, 1222.49362201, -0.41897216, -0.28867794),
}
# name -> (icon, colour/character, brightness rank, optics note)
_PLANET_LOOK = {
    "Mercury": ("☿️", "a shy point hugging the twilight", 1.5,
                "binoculars help, but sweep only after the sun is "
                "fully down"),
    "Venus": ("♀️", "dazzling white, by far the brightest thing "
              "after the moon", 5.0,
              "binoculars may show its crescent phase"),
    "Mars": ("♂️", "a steady orange-red point", 3.0,
             "its colour is the giveaway — no star is that orange"),
    "Jupiter": ("♃", "cream-white and outshining every star", 4.0,
                "steady binoculars show up to four moons in a line"),
    "Saturn": ("🪐", "a steady golden point that does not twinkle",
               2.5, "the rings need a telescope; to the eye it is "
               "the calm golden 'star'"),
}

def _helio_xyz(name, dt_utc):
    """Heliocentric ecliptic position (AU) from Keplerian elements."""
    el = _PLANET_ELEMENTS[name]
    T = ((dt_utc - datetime(2000, 1, 1, 12, tzinfo=timezone.utc))
         .total_seconds() / 86400 / 36525)
    a, e, inc, mean_long, long_peri, node = (
        el[k] + el[k + 6] * T for k in range(6))
    arg_peri = math.radians(long_peri - node)
    mean_anom = math.radians((mean_long - long_peri) % 360)
    ecc_anom = mean_anom + e * math.sin(mean_anom)
    for _ in range(12):  # Newton solve of Kepler's equation
        ecc_anom -= ((ecc_anom - e * math.sin(ecc_anom) - mean_anom)
                     / (1 - e * math.cos(ecc_anom)))
    xp = a * (math.cos(ecc_anom) - e)
    yp = a * math.sqrt(1 - e * e) * math.sin(ecc_anom)
    true_anom = math.atan2(yp, xp)
    r = math.hypot(xp, yp)
    inc, node = math.radians(inc), math.radians(node)
    u = true_anom + arg_peri
    return (r * (math.cos(node) * math.cos(u)
                 - math.sin(node) * math.sin(u) * math.cos(inc)),
            r * (math.sin(node) * math.cos(u)
                 + math.cos(node) * math.sin(u) * math.cos(inc)),
            r * math.sin(u) * math.sin(inc))

def _planet_altaz(name, dt, lat, lon, earth=None):
    """Altitude, azimuth, solar elongation and distance for a planet."""
    dt_utc = dt.astimezone(timezone.utc)
    ex, ey, ez = earth or _helio_xyz("Earth", dt_utc)
    px, py, pz = _helio_xyz(name, dt_utc)
    x, y, z = px - ex, py - ey, pz - ez
    eps = math.radians(23.43928)  # obliquity of the ecliptic
    yeq = y * math.cos(eps) - z * math.sin(eps)
    zeq = y * math.sin(eps) + z * math.cos(eps)
    dist = math.sqrt(x * x + y * y + z * z)
    ra = math.degrees(math.atan2(yeq, x)) % 360
    dec = math.degrees(math.asin(zeq / dist))
    days = ((dt_utc - datetime(2000, 1, 1, 12, tzinfo=timezone.utc))
            .total_seconds() / 86400)
    lst = (280.46061837 + 360.98564736629 * days + lon) % 360
    hour = math.radians((lst - ra + 540) % 360 - 180)
    phi, decr = math.radians(lat), math.radians(dec)
    alt = math.degrees(math.asin(
        math.sin(decr) * math.sin(phi)
        + math.cos(decr) * math.cos(phi) * math.cos(hour)))
    az = (math.degrees(math.atan2(
        math.sin(hour),
        math.cos(hour) * math.sin(phi)
        - math.tan(decr) * math.cos(phi))) + 180) % 360
    earth_dist = math.sqrt(ex * ex + ey * ey + ez * ez)
    elong = math.degrees(math.acos(max(-1.0, min(1.0,
        (-ex * x - ey * y - ez * z) / (earth_dist * dist)))))
    return alt, az, elong, dist

def planet_watch(sunset_dt, lat, lon, low, mid, high, visibility_km,
                 score, twilight=None, moon=None, storm_veto=False):
    """After the afterglow: which planets own tonight's sky?

    The sunset plan ends at true night, but the best reason to stay
    out is often a planet. Positions come from JPL's approximate
    Keplerian elements (no extra API call, good to about a degree —
    plenty for a compass bearing and a fist-width altitude). Each
    naked-eye planet is placed at blue-hour end, then scanned
    through the evening for its rise/set across the useful 8-degree
    line, and judged against the same forecast cloud that scored
    the sunset. A planet within 12 degrees of the sun is honestly
    reported lost in the glare, never promised."""
    civil = None
    if twilight:
        civil = next((ph["minutes_from_sunset"]
                      for ph in twilight["phases"]
                      if ph["key"] == "civil_dusk"), None)
    dusk_offset = civil if civil is not None else 45
    dusk = sunset_dt + timedelta(minutes=dusk_offset)
    cloud = max(low, mid, round(high * 0.6))
    planets = []
    for name in ("Mercury", "Venus", "Mars", "Jupiter", "Saturn"):
        icon, look, rank, optics = _PLANET_LOOK[name]
        alt, az, elong, dist = _planet_altaz(name, dusk, lat, lon)
        # Scan the evening in 15-minute steps for the useful-altitude
        # crossings: first rise to 8 degrees, and set back below it.
        rise_at = set_at = None
        prev_alt = None
        for step in range(0, 41):  # sunset .. sunset+10 h
            at = sunset_dt + timedelta(minutes=15 * step)
            a_now = _planet_altaz(name, at, lat, lon)[0]
            if prev_alt is not None:
                if prev_alt < 8 <= a_now and rise_at is None \
                        and at >= dusk:
                    rise_at = at
                if prev_alt >= 8 > a_now and at > dusk \
                        and set_at is None:
                    set_at = at
            prev_alt = a_now
        if elong < 12:
            status = "too_close_to_sun"
            note = (f"only {elong:.0f}° from the sun — lost in the "
                    "glare tonight")
        elif alt >= 8:
            status = "visible"
            note = (f"≈{alt:.0f}° up facing {round(az) % 360}° "
                    f"{COMPASS8[round(az / 45) % 8]} at blue-hour end"
                    + (f", sinks below useful height ≈{set_at:%H:%M}"
                       if set_at else ", up for the evening"))
        elif alt >= 3:
            status = "low"
            note = (f"low at blue-hour end, ≈{alt:.0f}° up facing "
                    f"{round(az) % 360}° "
                    f"{COMPASS8[round(az / 45) % 8]} — needs a clear "
                    "horizon that way")
        elif rise_at is not None:
            r_alt, r_az, _, _ = _planet_altaz(name, rise_at, lat, lon)
            status = "rising_later"
            note = (f"below the horizon at dusk, climbs to a useful "
                    f"height ≈{rise_at:%H:%M} facing "
                    f"{round(r_az) % 360}° "
                    f"{COMPASS8[round(r_az / 45) % 8]}")
        else:
            status = "not_evening"
            note = "not an evening planet tonight (morning sky or " \
                   "below the horizon all evening)"
        planets.append({
            "name": name, "icon": icon, "look": look, "optics": optics,
            "status": status, "note": note,
            "altitude_deg": round(alt), "azimuth_deg": round(az) % 360,
            "compass": COMPASS8[round(az / 45) % 8],
            "elongation_deg": round(elong),
            "distance_au": round(dist, 2),
            "rise_time": f"{rise_at:%H:%M}" if rise_at else None,
            "set_time": f"{set_at:%H:%M}" if set_at else None,
            "_rank": rank,
        })
    up = [pl for pl in planets if pl["status"] in ("visible", "low")]
    rising = [pl for pl in planets if pl["status"] == "rising_later"]
    best = (max(up, key=lambda pl: pl["_rank"] + pl["altitude_deg"] / 30)
            if up else
            max(rising, key=lambda pl: pl["_rank"]) if rising else None)
    for pl in planets:
        del pl["_rank"]
    if best and best["status"] == "visible" \
            and best["altitude_deg"] >= 15 and cloud < 55:
        level = "promising"
    elif (up or rising) and cloud < 70:
        level = "possible"
    elif up or rising:
        level = "watch"
    else:
        level = "unlikely"
    dusk_label = f"{dusk:%H:%M}"
    if storm_veto and level in ("promising", "possible"):
        headline = (f"🪐 {best['name']} would own the post-sunset sky "
                    f"tonight, but the thunderstorm veto wins — "
                    "planet-watching from indoors only.")
    elif level == "promising":
        headline = (f"🪐 {best['name']} is tonight's planet: at "
                    f"blue-hour end ({dusk_label}) it stands "
                    f"≈{best['altitude_deg']}° up facing "
                    f"{best['azimuth_deg']}° {best['compass']} — "
                    f"{best['look']}. Stay past the afterglow for it.")
    elif level == "possible" and best["status"] == "rising_later":
        headline = (f"🪐 No bright planet at dusk, but {best['name']} "
                    f"climbs into view later — {best['note']}. "
                    "Worth a second trip outside.")
    elif level == "possible":
        headline = (f"🪐 {best['name']} is up after sunset: "
                    f"{best['note']} — {best['look']}.")
    elif level == "watch":
        headline = (f"🪐 {best['name']} is geometrically up tonight "
                    f"({best['note']}), but forecast cloud "
                    f"({cloud}%) will likely hide it — check for gaps.")
    elif cloud >= 70 and best:
        headline = (f"☁️ {best['name']} is up there tonight "
                    f"({best['note']}), but cloud ({cloud}%) should "
                    "hide the planets along with the stars.")
    else:
        headline = ("🪐 No naked-eye planet owns tonight's evening "
                    "sky — the bright ones are morning objects or "
                    "too close to the sun right now.")
    actions = []
    if best and level in ("promising", "possible") and not storm_veto:
        if best["status"] in ("visible", "low"):
            fists = max(1, round(best["altitude_deg"] / 10))
            actions.append({"icon": "✊", "text": (
                f"Face {best['azimuth_deg']}° {best['compass']} at "
                f"{dusk_label} and stack about {fists} fist"
                f"{'s' if fists > 1 else ''} (one fist ≈10°) above "
                f"the horizon: {best['name']} is the steady point "
                "that does not twinkle like a star.")})
        elif best["rise_time"]:
            actions.append({"icon": "⏰", "text": (
                f"Set a nudge for {best['rise_time']}: {best['name']} "
                f"reaches a useful height facing "
                f"{best['azimuth_deg']}° {best['compass']} then and "
                "climbs roughly a fist every 40 minutes after.")})
        actions.append({"icon": "🔭", "text": (
            f"{best['name']}: {best['optics']}.")})
        others = [pl for pl in planets if pl is not best
                  and pl["status"] in ("visible", "low",
                                       "rising_later")]
        if others:
            actions.append({"icon": "🪐", "text": (
                "Also tonight: " + "; ".join(
                    f"{pl['name']} — {pl['note']}" for pl in others)
                + ".")})
    moon_note = ""
    if moon and moon.get("illumination_pct", 0) >= 70:
        moon_note = (f" The {moon['illumination_pct']}% moon washes "
                     "out faint stars but barely dents a bright "
                     "planet.")
    detail = (f"Why: positions at blue-hour end ({dusk_label}) from "
              f"orbital geometry; forecast cloud {cloud}% (low "
              f"{low}% / mid {mid}% / high {high}%), visibility "
              f"{visibility_km:.0f} km.{moon_note}")
    return {"level": level, "dusk_time": dusk_label,
            "best": best["name"] if best else None,
            "planets": planets, "headline": headline,
            "detail": detail, "actions": actions,
            "method": ("planet positions from JPL approximate "
                       "Keplerian orbital elements (no extra API "
                       "call, good to about a degree — enough for a "
                       "compass bearing and fist-width altitude), "
                       "judged against the forecast cloud at the "
                       "sunset hour, which may drift by dusk")}

def _radec_altaz(ra_deg, dec_deg, dt, lat, lon):
    """Altitude/azimuth of a fixed RA/Dec point (LST from GMST)."""
    dt_utc = dt.astimezone(timezone.utc)
    days = ((dt_utc - datetime(2000, 1, 1, 12, tzinfo=timezone.utc))
            .total_seconds() / 86400)
    lst = (280.46061837 + 360.98564736629 * days + lon) % 360
    hour = math.radians((lst - ra_deg + 540) % 360 - 180)
    phi, decr = math.radians(lat), math.radians(dec_deg)
    alt = math.degrees(math.asin(
        math.sin(decr) * math.sin(phi)
        + math.cos(decr) * math.cos(phi) * math.cos(hour)))
    az = (math.degrees(math.atan2(
        math.sin(hour),
        math.cos(hour) * math.sin(phi)
        - math.tan(decr) * math.cos(phi))) + 180) % 360
    return alt, az

def dark_sky_watch(h, di, sunset_dt, lat, lon, low, mid, high, vis,
                   twilight, moon, storm_veto=False):
    """After true night: is tonight actually dark, and is the Milky
    Way core up?

    Sunset people stop at the afterglow, but the same forecast can
    judge the night: astronomical dusk from the twilight timeline
    (or its honest absence — white nights), forecast cloud and
    visibility through the first dark hours, moonlight washout from
    the lunar cycle, and the galactic centre (RA 17h45m, Dec -29
    degrees) placed by sidereal time and scanned through the night
    for its highest point. The bright core is seasonal — in northern
    winter it is a daytime object and the agent says so instead of
    promising a Milky Way that is not there; only the faint winter
    band remains. Light pollution is the one thing the forecast
    cannot see, so the limiting magnitude is labelled an
    away-from-town estimate with the in-town penalty stated. No
    extra API call."""
    astro = next((ph["minutes_from_sunset"] for ph in twilight["phases"]
                  if ph["key"] == "astronomical_dusk"), None)
    illum = (moon or {}).get("illumination_pct", 0)
    # Night cloud/visibility from true night (or sunset+2h when the
    # sun never gets there) through the next seven forecast hours.
    anchor = sunset_dt + timedelta(minutes=astro if astro is not None
                                   else 120)
    times = h.get("time") or []
    start_j = di * 24 + sunset_dt.hour + max(
        0, math.ceil(((astro if astro is not None else 120)) / 60))
    night = []
    for j in range(start_j, start_j + 7):
        if j >= len(times):
            break
        layers = []
        for var in ("cloud_cover_low", "cloud_cover_mid",
                    "cloud_cover_high"):
            series = h.get(var) or []
            layers.append(series[j] if j < len(series)
                          and series[j] is not None else None)
        if any(v is None for v in layers):
            continue
        combined = 100 * (1 - math.prod(1 - v / 100 for v in layers))
        vis_series = h.get("visibility") or []
        night.append({"time": times[j][11:16], "iso": times[j],
                      "cloud": combined,
                      "visibility_km": (vis_series[j] / 1000
                                        if j < len(vis_series)
                                        and vis_series[j] is not None
                                        else None)})
    if night:
        night_cloud = round(sum(n["cloud"] for n in night) / len(night))
        clearest = min(night, key=lambda n: n["cloud"])
        nvis = [n["visibility_km"] for n in night
                if n["visibility_km"] is not None]
        night_vis = round(sum(nvis) / len(nvis), 1) if nvis else vis
        cloud_source = "forecast cloud through the first dark hours"
    else:  # last forecast day: fall back to the sunset hour, labelled
        night_cloud = round(100 * (1 - (1 - low / 100)
                                   * (1 - mid / 100)
                                   * (1 - high / 100)))
        clearest = None
        night_vis = vis
        cloud_source = "sunset-hour cloud (night hours beyond the forecast)"
    # Galactic centre scan, every 30 min for nine hours from dark.
    gc_ra, gc_dec = 266.405, -29.0
    alt_dark, az_dark = _radec_altaz(gc_ra, gc_dec, anchor, lat, lon)
    best_alt, best_at, best_az = alt_dark, anchor, az_dark
    for step in range(1, 19):
        at = anchor + timedelta(minutes=30 * step)
        a_now, az_now = _radec_altaz(gc_ra, gc_dec, at, lat, lon)
        if a_now > best_alt:
            best_alt, best_at, best_az = a_now, at, az_now
    core = {"altitude_at_dark_deg": round(alt_dark),
            "azimuth_at_dark_deg": round(az_dark) % 360,
            "max_altitude_deg": round(best_alt),
            "max_time": f"{best_at:%H:%M}",
            "max_azimuth_deg": round(best_az) % 360,
            "max_compass": COMPASS8[round(best_az / 45) % 8],
            "status": ("up" if best_alt >= 15 else
                       "low" if best_alt >= 5 else "absent")}
    parts = {
        "darkness": 25 if astro is not None else 0,
        "clear_sky": round(35 * (1 - night_cloud / 100)),
        "moonlight": round(20 * (1 - illum / 100)),
        "visibility": round(10 * min(1.0, (night_vis or 0) / 20)),
        "milky_way_core": round(10 * max(0.0, min(1.0, best_alt / 40))),
    }
    # Cloud gates everything: a dark, moonless night under a sealed
    # sky is not 60/100, so the raw parts are discounted by cover.
    score = round(sum(parts.values()) * (1 - 0.55 * night_cloud / 100))
    lim_mag = round(max(2.5, min(6.5,
        6.5 - 1.8 * night_cloud / 100 - 1.6 * illum / 100
        - max(0.0, 12 - (night_vis or 0)) / 12)), 1)
    if astro is None:
        level = "no_true_night"
    elif score >= 65 and night_cloud <= 40 and illum <= 70:
        level = "promising"
    elif score >= 45 and night_cloud <= 65:
        level = "possible"
    elif score >= 30:
        level = "watch"
    else:
        level = "unlikely"
    dark_label = f"{anchor:%H:%M}" if astro is not None else None
    if clearest and astro is not None:
        clearest_dt = datetime.fromisoformat(
            clearest["iso"]).replace(tzinfo=anchor.tzinfo)
        win_start = max(clearest_dt, anchor)
        best_window = (f"{win_start:%H:%M}–"
                       f"{win_start + timedelta(hours=2):%H:%M}")
    elif astro is not None:
        best_window = f"{dark_label}–{anchor + timedelta(hours=2):%H:%M}"
    else:
        best_window = None
    if storm_veto and level in ("promising", "possible"):
        headline = (f"🔭 The night itself scores {score}/100 for "
                    "stars, but the thunderstorm veto wins — "
                    "stargazing from indoors only.")
    elif level == "no_true_night":
        headline = ("🔭 No true night tonight: the sun never sinks "
                    "18° below the horizon here, so twilight lingers "
                    "and only the brightest stars and planets show. "
                    "Save the Milky Way for a darker season.")
    elif level == "promising" and core["status"] == "up":
        headline = (f"🔭 A real dark-sky night ({score}/100): true "
                    f"night from {dark_label}, and the Milky Way "
                    f"core peaks ≈{core['max_altitude_deg']}° up "
                    f"facing {core['max_azimuth_deg']}° "
                    f"{core['max_compass']} at {core['max_time']}. "
                    f"Best window {best_window} — stay out for it.")
    elif level == "promising":
        headline = (f"🔭 A real dark-sky night ({score}/100): true "
                    f"night from {dark_label} with a {illum}% moon. "
                    "The bright Milky Way core is out of season "
                    "tonight, but the star fields are worth the "
                    f"stay — best window {best_window}.")
    elif level == "possible":
        headline = (f"🔭 Stargazing is possible tonight "
                    f"({score}/100): true night from {dark_label}, "
                    f"night cloud ≈{night_cloud}%, moon {illum}% lit"
                    + (f", Milky Way core up to "
                       f"≈{core['max_altitude_deg']}° facing "
                       f"{core['max_azimuth_deg']}° "
                       f"{core['max_compass']} at {core['max_time']}"
                       if core["status"] != "absent" else
                       ", Milky Way core out of season")
                    + f". Clearest stretch ≈{best_window}.")
    elif level == "watch":
        headline = (f"🔭 Marginal stars tonight ({score}/100): "
                    f"night cloud ≈{night_cloud}% and a {illum}% "
                    "moon fight the dark — bright constellations "
                    "and planets, not faint fuzzies.")
    else:
        headline = (f"🔭 Not a stargazing night ({score}/100): "
                    f"night cloud ≈{night_cloud}%, moon {illum}% "
                    "lit — the sky keeps its stars to itself.")
    actions = []
    if level in ("promising", "possible") and not storm_veto:
        actions.append({"icon": "👀", "text": (
            "Give your eyes 20–30 minutes without a bright screen "
            "before judging the sky — dark adaptation is most of "
            "the telescope you own.")})
        if core["status"] != "absent":
            fists = max(1, round(core["max_altitude_deg"] / 10))
            actions.append({"icon": "🌌", "text": (
                f"Face {core['max_azimuth_deg']}° "
                f"{core['max_compass']} around {core['max_time']} "
                f"and stack about {fists} fist"
                f"{'s' if fists > 1 else ''} above the horizon: "
                "the bright core sits there, brightest low and "
                "fading as it climbs.")})
        else:
            actions.append({"icon": "✨", "text": (
                "No bright core tonight — hunt the faint winter "
                "band overhead and the bright constellations "
                "instead, and save the core for its season.")})
        actions.append({"icon": "🔴", "text": (
            "Red torch or a dimmed red screen only; one white "
            "phone blast costs you the adaptation you just earned.")})
    detail = (f"Why: {'true night from ' + dark_label if dark_label else 'no astronomical dusk'}, "
              f"{cloud_source} ≈{night_cloud}%, moon {illum}% lit, "
              f"night visibility ≈{night_vis:.0f} km. Away from town "
              f"lights expect stars to about magnitude {lim_mag}; "
              f"in town nearer {max(2.0, round(lim_mag - 2, 1))} — "
              "light pollution is the one thing the forecast "
              "cannot see.")
    return {"level": level, "score": score, "score_parts": parts,
            "true_night_at": dark_label, "best_window": best_window,
            "night_cloud_pct": night_cloud,
            "night_visibility_km": night_vis,
            "moon_illumination_pct": illum,
            "limiting_magnitude": lim_mag, "milky_way": core,
            "headline": headline, "detail": detail,
            "actions": actions,
            "method": ("astronomical dusk from solar geometry, "
                       "forecast cloud/visibility through the first "
                       "dark hours, moonlight from the lunar cycle, "
                       "and the galactic centre (RA 17h45m, Dec "
                       "-29°) placed by sidereal time and scanned "
                       "through the night; limiting magnitude is an "
                       "away-from-town estimate — your local light "
                       "pollution is not in any forecast")}


def horizon_watch(d, lat, sunset_dt, az, score, peak, storm_veto=False):
    """Your skyline, not the textbook horizon.

    Official sunset assumes a flat horizon, but most people watch over
    roofs and trees: a skyline only 3 degrees high (a 10 m roof 190 m
    away) hides the disc many minutes before the printed sunset, and
    at high latitudes, where the sun sets at a shallow angle, the same
    roof steals far more. From the same hour-angle geometry as the
    twilight timeline the agent times when the disc's upper limb
    crosses a raised horizon of 0-10 degrees (semidiameter plus
    Bennett refraction, so 0 degrees reproduces the official sunset),
    and the page lets you slide to your own skyline. The colour above
    the skyline does not care: peak glow can still land after the
    disc is gone, and the headline says so instead of sending you
    home at disc-hidden. Degenerate polar geometry reports 'unknown'.
    """
    decl = math.radians(-23.44 * math.cos(
        math.radians(360 / 365 * (d.timetuple().tm_yday + 10))))
    phi = math.radians(max(-89.0, min(89.0, lat)))
    def hour_angle(alt_deg):
        cos_h = ((math.sin(math.radians(alt_deg))
                  - math.sin(phi) * math.sin(decl))
                 / max(1e-6, math.cos(phi) * math.cos(decl)))
        if cos_h < -1 or cos_h > 1:
            return None
        return math.degrees(math.acos(cos_h))
    def refraction_deg(angle):
        # Bennett: arcminutes = cot(angle + 7.31/(angle+4.4)).
        return (1.0 / math.tan(math.radians(
            angle + 7.31 / (angle + 4.4)))) / 60.0
    base = hour_angle(-0.833)
    rows = []
    if base is not None:
        for angle in range(0, 11):
            centre = angle - 0.267 - refraction_deg(angle)
            h = hour_angle(centre)
            if h is None:
                continue
            mins = (base - h) / 15 * 60  # minutes before official sunset
            hidden = sunset_dt - timedelta(minutes=mins)
            rows.append({
                "angle_deg": angle,
                "disc_hidden": f"{hidden:%H:%M}",
                "minutes_before_sunset": round(mins),
                "framed_by": f"{hidden - timedelta(minutes=10):%H:%M}",
            })
    examples = [
        {"label": "a 6 m house 115 m away", "angle_deg": 3},
        {"label": "a 10 m roof 190 m away", "angle_deg": 3},
        {"label": "a 20 m block 230 m away", "angle_deg": 5},
        {"label": "an 8 m tree 90 m away", "angle_deg": 5},
        {"label": "a 15 m building 85 m away", "angle_deg": 10},
    ]
    method = ("disc upper limb crossing a raised horizon: hour-angle "
              "geometry anchored on the forecast sunset, semidiameter "
              "0.267 degrees plus Bennett refraction, so a 0 degree "
              "skyline reproduces the official sunset; your exact "
              "skyline angle is the uncertain part")
    if len(rows) < 4:
        return {"level": "unknown", "rows": [], "examples": examples,
                "headline": ("🏙️ Horizon coach: the sun's path is too "
                             "shallow here today to time a raised "
                             "skyline honestly."),
                "detail": ("Degenerate solar geometry for this date and "
                           "latitude — no disc-hidden time is invented."),
                "actions": [], "method": method}
    three = next(r for r in rows if r["angle_deg"] == 3)
    peak_time = (peak or {}).get("peak_time")
    headline = (f"Official sunset {sunset_dt:%H:%M} assumes a flat "
                f"horizon — a 3° skyline toward {az}° hides the disc "
                f"at {three['disc_hidden']}, "
                f"{three['minutes_before_sunset']} min early tonight.")
    detail = (f"Slide to your own skyline below: a fist at arm's "
              f"length is about 10°, three fingers about 5°, a thumb "
              f"about 2° (hands vary, so treat it as a guide). "
              + (f"Colour above the skyline can still peak at "
                 f"{peak_time} — disc-hidden is not home time."
                 if peak_time else
                 "Colour above the skyline outlasts the disc — "
                 "disc-hidden is not home time."))
    actions = [
        {"icon": "✊", "text": ("Estimate your skyline toward "
                               f"{az}° with your hand, then set the "
                               "slider — the plan re-times itself.")},
        {"icon": "⏰", "text": ("Be framed 10 minutes before your "
                               "disc-hidden time, not before the "
                               "printed sunset.")},
        {"icon": "↔️", "text": ("A few steps sideways or one floor up "
                               "can drop a roofline by degrees — "
                               "cheaper than arriving earlier.")},
    ]
    if storm_veto:
        headline = ("🏙️ Horizon coach stands down tonight — the "
                    "thunderstorm veto wins; the skyline maths is "
                    "here for the next clear evening. " + headline)
    return {"level": "coach", "rows": rows, "examples": examples,
            "three_deg": three, "headline": headline,
            "detail": detail, "actions": actions, "method": method}

def lens_dew_watch(h, i, score, storm_veto=False):
    """Lens dew: the fog that forms on your glass, not on the road.

    Fog/frost watch guards the ride home; this guards the photos. A
    lens radiates heat to a clear sky and cools below air temperature,
    so when the temperature/dew-point spread closes to ~1.5°C in
    saturated, calm air the front element mists mid-shoot — the classic
    ruined blue-hour frame. Below freezing the same moisture frosts
    the glass instead. The window is the shooting window, an hour
    before sunset to two after. Missing dew-point data reports
    'unknown', never an assumed dry lens."""
    temps = h.get("temperature_2m") or []
    dews = h.get("dew_point_2m") or []
    rhs = h.get("relative_humidity_2m") or []
    winds = h.get("wind_speed_10m") or []
    times = h.get("time") or []
    rows = []
    for j in range(max(0, i - 1), min(len(times), i + 3)):
        temp = temps[j] if j < len(temps) else None
        dew = dews[j] if j < len(dews) else None
        if temp is None or dew is None:
            continue
        rows.append({"time": times[j][11:16], "temp": temp,
                     "spread": temp - dew,
                     "rh": rhs[j] if j < len(rhs) else None,
                     "wind": winds[j] if j < len(winds) else None})
    method = ("temperature/dew-point spread + humidity + wind, "
              "sunset −1 h to +2 h; glass radiating to a clear sky "
              "cools below air temperature, so a spread near 1.5°C "
              "in saturated calm air mists the front element")
    if not rows:
        return {"level": "unknown", "frost_on_lens": False,
                "headline": "Lens-dew check unavailable right now.",
                "detail": ("The forecast carried no dew-point data, so "
                           "no lens-dew call could be made — check the "
                           "front element between shots yourself."),
                "actions": [], "worst_time": None,
                "min_spread_c": None, "max_rh_pct": None,
                "method": method}
    worst = min(rows, key=lambda r: r["spread"])
    spread = worst["spread"]
    rh = worst["rh"]
    wind = worst["wind"]
    frost = worst["temp"] <= 0 and spread <= 2.5
    if spread <= 1.5 and (rh is None or rh >= 80):
        level = "high"
    elif spread <= 3.0 and (rh is None or rh >= 70):
        level = "medium"
    else:
        level = "low"
    if level == "high" and wind is not None and wind >= 20:
        level = "medium"  # moving air keeps glass at air temperature
    rh_txt = f", humidity {rh:.0f}%" if rh is not None else ""
    if level == "high":
        headline = (f"💧 Lens dew likely around {worst['time']}: the "
                    f"temperature/dew-point spread closes to "
                    f"{spread:.1f}°C{rh_txt} — expect the front "
                    f"element to mist between shots"
                    + (" and frost over below freezing." if frost
                       else "."))
    elif level == "medium":
        headline = (f"💧 Lens dew possible around {worst['time']}: "
                    f"spread down to {spread:.1f}°C{rh_txt} — check "
                    f"the glass before the peak-glow frames.")
    else:
        headline = (f"💧 Lens should stay clear: the spread holds at "
                    f"{spread:.1f}°C or wider through the shoot"
                    f"{rh_txt}.")
    detail = (f"Why: closest approach {spread:.1f}°C at "
              f"{worst['time']} (air {worst['temp']:.0f}°C"
              + (f", wind {wind:.0f} km/h" if wind is not None else "")
              + "). A hood slows radiative cooling; a warm pocket "
                "does the opposite for batteries.")
    actions = []
    if level in ("high", "medium"):
        actions = [
            {"icon": "🧢", "text": "Lens cap or hood on between shots; "
             "point the glass slightly down while you wait."},
            {"icon": "🧽", "text": "Microfibre cloth in a dry pocket — "
             "never a shirt hem, and never breathe on the glass to "
             "clean it, that is the moisture you are fighting."},
            {"icon": "🔋", "text": "Spare battery in an inside pocket: "
             "cold, damp evenings drain cells faster than the gauge "
             "admits."},
            {"icon": "🎒", "text": "Bag the camera before you step back "
             "into warm indoor air and let it warm up sealed — "
             "condensation forms on cold glass in warm rooms too."}]
        if frost:
            actions.insert(1, {"icon": "❄️", "text": "Below freezing "
                               "the mist freezes: do not scrape the "
                               "glass — warm it with a hand through "
                               "the cloth, or swap to a dry lens."})
    if storm_veto and level in ("high", "medium"):
        headline = ("💧 Lens-dew coach stands down tonight — the "
                    "thunderstorm veto wins; keep the glass dry "
                    "indoors. " + headline)
    return {"level": level, "frost_on_lens": frost,
            "headline": headline, "detail": detail,
            "actions": actions, "worst_time": worst["time"],
            "min_spread_c": round(spread, 1),
            "max_rh_pct": (round(max(r["rh"] for r in rows
                                     if r["rh"] is not None))
                           if any(r["rh"] is not None for r in rows)
                           else None),
            "method": method}

def smoke_haze_watch(aerosol, day, hour, score, aqi_value, pm25,
                     visibility_km, storm_veto=False, day_index=0):
    """Smoke & dust haze: the air itself is a filter tonight.

    The score grades cloud; it cannot see the aerosol between you and
    the sun. Wildfire smoke and desert dust redden the disc far beyond
    a clean sunset — and past a point they swallow it whole, the sun
    fading out well above the horizon while the score still promises
    a show. Aerosol optical depth (AOD, CAMS via Open-Meteo) measures
    that filter: under ~0.1 the air is crystal, 0.2-0.4 deepens the
    red, 0.4+ turns the sun blood-red and dim, 0.8+ can erase it.
    Dust vs fine-particle share hints at the source (labelled a hint,
    not a certainty), and the direct-sun figure is Beer-Lambert at
    10 degrees elevation. Health outranks the photo: a smoky sunset
    is watched from a window, not ridden into. Missing data reports
    'unknown', never assumed clean air."""
    rows = []
    for hh in (hour - 1, hour, hour + 1):
        if 0 <= hh <= 23:
            v = (aerosol or {}).get(f"{day}T{hh:02d}:00")
            if v and v[0] is not None:
                rows.append({"time": f"{hh:02d}:00", "aod": v[0],
                             "dust": v[1], "pm10": v[2]})
    method = ("aerosol optical depth at 550 nm (CAMS via Open-Meteo) "
              "around sunset, dust/PM10 and PM2.5/PM10 shares hinting "
              "at the source, direct-sun estimate by Beer-Lambert at "
              "10° elevation; a model forecast, not a measurement")
    if not rows:
        return {"level": "unknown", "aod": None, "source_hint": None,
                "direct_sun_pct": None, "dust_ugm3": None,
                "pm10_ugm3": None, "worst_time": None, "actions": [],
                "headline": "🟠 Smoke-haze check unavailable right now.",
                "detail": (("That day sits beyond the aerosol "
                            "model's ~4-day horizon, so no haze call "
                            "yet — it fills in as the day approaches."
                            if day_index >= 4 else
                            "The aerosol forecast did not arrive, so "
                            "no haze call could be made.") +
                           " A sun that looks oddly dim or red well "
                           "above the horizon is the tell-tale sign "
                           "yourself."),
                "method": method}
    worst = max(rows, key=lambda r: r["aod"])
    aod, dust, pm10 = worst["aod"], worst["dust"], worst["pm10"]
    if aod < 0.1:
        level = "crystal"
    elif aod < 0.2:
        level = "clear"
    elif aod < 0.4:
        level = "hazy"
    elif aod < 0.8:
        level = "smoky"
    else:
        level = "thick"
    if dust is not None and pm10 and dust >= 20 and dust / pm10 >= 0.5:
        source = "desert dust"
    elif pm25 is not None and pm10 and pm25 / pm10 >= 0.6 and aod >= 0.2:
        source = "fine particles — smoke or urban haze"
    elif aod >= 0.2:
        source = "mixed aerosol"
    else:
        source = "clean air"
    disc = round(100 * math.exp(-aod / math.sin(math.radians(10))))
    health = ""
    if aqi_value is not None and aqi_value > 150:
        health = (" US AQI is unhealthy — skip the ride and watch "
                  "from a window; no sunset is worth breathing this.")
    elif aqi_value is not None and aqi_value > 100:
        health = (" Air is unhealthy for sensitive groups — keep the "
                  "ride short and easy, mask if you have one.")
    if level == "crystal":
        headline = (f"🟠 Crystal air (aerosol depth {aod:.2f}): nothing "
                    f"between you and the sun but sky — colours will "
                    f"be clean and true, the disc sharp to the horizon.")
    elif level == "clear":
        headline = (f"🟠 Fairly clear air (aerosol depth {aod:.2f}): a "
                    f"touch of haze to warm the colours, no dimming "
                    f"worth planning around.")
    elif level == "hazy":
        headline = (f"🟠 Hazy glow (aerosol depth {aod:.2f}, looks "
                    f"like {source}): expect a deeper red sun than the "
                    f"score alone suggests — the air is doing half "
                    f"the painting.{health}")
    elif level == "smoky":
        headline = (f"🟠 Smoky sunset (aerosol depth {aod:.2f}, looks "
                    f"like {source}): a blood-red, dimmed disc is "
                    f"likely and it may fade before the horizon — "
                    f"arrive early, the show ends ahead of schedule."
                    f"{health}")
    else:
        headline = (f"🟠 Thick haze (aerosol depth {aod:.2f}, looks "
                    f"like {source}): the sun may vanish into the murk "
                    f"well above the horizon whatever the cloud score "
                    f"says — treat any colour as a bonus.{health}")
    detail = (f"Why: aerosol depth peaks at {aod:.2f} around "
              f"{worst['time']}"
              + (f", dust {dust:.0f} µg/m³" if dust is not None else "")
              + (f", PM10 {pm10:.0f} µg/m³" if pm10 is not None else "")
              + (f", PM2.5 {pm25:.0f} µg/m³" if pm25 is not None else "")
              + f"; direct sun at 10° up ≈ {disc}% of a clear evening"
              + (f", visibility {visibility_km:.0f} km"
                 if visibility_km is not None else "") + ".")
    actions = []
    if level in ("hazy", "smoky", "thick"):
        actions = [
            {"icon": "🎨", "text": (
                "Lock white balance (daylight or ~5500 K): auto white "
                "balance helpfully removes exactly the red you came "
                "for.")},
            {"icon": "🌇", "text": (
                "Shoot earlier than usual — a hazed sun dims fast and "
                "can disappear minutes before the printed sunset; "
                "silhouettes against the glow beat the disc itself.")},
            {"icon": "👁️", "text": (
                "A dimmed sun is not a safe sun through a lens or "
                "binoculars: frame on the screen, never stare through "
                "optics at it.")}]
        if aqi_value is not None and aqi_value > 100:
            actions.insert(0, {"icon": "😷", "text": (
                "Well-fitting mask (FFP2/N95) for the ride, and keep "
                "the effort easy — you breathe far more air cycling "
                "than standing at the spot.")})
    if storm_veto and level in ("hazy", "smoky", "thick"):
        headline = ("🟠 Smoke-haze watch stands down tonight — the "
                    "thunderstorm veto wins; watch the murk from "
                    "indoors. " + headline)
    return {"level": level, "aod": round(aod, 2),
            "source_hint": source, "direct_sun_pct": disc,
            "dust_ugm3": round(dust) if dust is not None else None,
            "pm10_ugm3": round(pm10) if pm10 is not None else None,
            "worst_time": worst["time"], "headline": headline,
            "detail": detail, "actions": actions, "method": method}

def mirror_watch(h, i, score, rain, spot_name, storm_veto=False):
    """Mirror water: will the lake double the sky tonight?

    The score grades the sky; nobody grades the water it reflects in.
    A reflection needs the surface calm — sustained wind roughens it
    and gusts stipple it between lulls — so the agent reads hourly
    wind and gusts from an hour before sunset to two after, folds
    gusts into an effective wind, and calls the surface glassy,
    rippled, textured, choppy or rough (with the Beaufort number).
    Glassy water under a 60+ sky is the double-sunset shot; the same
    calm under a grey sky reflects grey, and rain dimples even a
    calm surface, so both honestly downgrade the call. The forecast
    wind is at 10 m over land: a sheltered shore runs calmer than
    the number, an exposed fetch rougher — said out loud, not hidden.
    Missing wind data reports 'unknown', never an assumed mirror."""
    winds = h.get("wind_speed_10m") or []
    gusts = h.get("wind_gusts_10m") or []
    times = h.get("time") or []
    rows = []
    for j in range(max(0, i - 1), min(len(times), i + 3)):
        wind = winds[j] if j < len(winds) else None
        if wind is None:
            continue
        gust = gusts[j] if j < len(gusts) else None
        eff = wind + (0.25 * max(0.0, gust - wind)
                      if gust is not None else 0.0)
        rows.append({"time": times[j][11:16], "wind_kmh": round(wind),
                     "gusts_kmh": (round(gust) if gust is not None
                                   else None),
                     "effective_kmh": round(eff, 1),
                     "is_sunset_hour": j == i})
    method = ("hourly wind + gusts, sunset −1 h to +2 h; gusts fold "
              "into an effective wind (wind + ¼ of the gust excess) "
              "and the calmest hour sets the surface call — glassy "
              "≤7, rippled ≤13, textured ≤20, choppy ≤30 km/h "
              "effective. Forecast wind is at 10 m over land, so a "
              "sheltered shore runs calmer and an exposed fetch "
              "rougher than the number")
    if not rows:
        return {"level": "unknown", "surface": None,
                "headline": "🪞 Mirror-water check unavailable "
                            "right now.",
                "detail": ("The forecast carried no wind data, so "
                           "no reflection call could be made — "
                           "judge the surface when you arrive."),
                "actions": [], "rows": [], "calmest_time": None,
                "calmest_effective_kmh": None, "beaufort": None,
                "method": method}
    calm = min(rows, key=lambda r: r["effective_kmh"])
    eff = calm["effective_kmh"]
    if eff <= 7:
        surface = "glassy"
    elif eff <= 13:
        surface = "rippled"
    elif eff <= 20:
        surface = "textured"
    elif eff <= 30:
        surface = "choppy"
    else:
        surface = "rough"
    beaufort = next((b for b, cap in enumerate(
        [1, 6, 12, 20, 29, 39, 50, 62, 75, 89, 103, 118])
        if calm["wind_kmh"] < cap), 12)
    waterside = any(k in spot_name for k in
                    ("Lakeside", "Riverside", "Wetland"))
    if surface == "glassy" and score >= 60:
        level = "promising"
    elif (surface in ("glassy", "rippled") and score >= 40) or \
            (surface == "rippled" and score >= 60):
        level = "possible"
    elif surface == "textured" and score >= 60:
        level = "watch"
    else:
        level = "low"
    rain_note = ""
    if rain >= 50 and level == "promising":
        level = "possible"
        rain_note = (f" Rain chance {rain}% though — raindrops "
                     "dimple even a calm surface, so shoot between "
                     "showers.")
    gust_txt = (f", gusts {calm['gusts_kmh']} km/h"
                if calm["gusts_kmh"] is not None else "")
    facts = (f"calmest around {calm['time']}: wind "
             f"{calm['wind_kmh']} km/h{gust_txt} "
             f"(Beaufort {beaufort})")
    if level == "promising":
        headline = (f"🪞 Mirror water tonight — {facts}, so the "
                    f"surface should sit glassy and double the sky"
                    + (" at your waterside spot." if waterside else
                       "; worth standing by water for it.")
                    + rain_note)
    elif level == "possible":
        headline = (f"🪞 Reflection possible — {facts}; expect a "
                    f"{surface} surface that smears the colours "
                    f"rather than mirroring them." + rain_note)
    elif level == "watch":
        headline = (f"🪞 Textured water — {facts}; no mirror, but "
                    "the ripple will glitter under the colour.")
    elif surface in ("glassy", "rippled"):
        headline = (f"🪞 Calm water, quiet sky — {facts}, but a "
                    f"{score}/100 sky reflected is still "
                    f"{score}/100; save the mirror shot for a "
                    "better evening.")
    else:
        headline = (f"🪞 No mirror tonight — {facts}; a {surface} "
                    "surface breaks the reflection into glitter.")
    detail = ("Why: " + "; ".join(
        f"{r['time']} {r['wind_kmh']} km/h"
        + (f"/gusts {r['gusts_kmh']}" if r["gusts_kmh"] is not None
           else "") for r in rows)
        + ". Sheltered corners calm first — the lee of a bank or "
          "reed bed can mirror while open water still ripples.")
    actions = []
    if level in ("promising", "possible") and not storm_veto:
        actions = [
            {"icon": "🪞", "text": "Get low at the water's edge: "
             "the lower the camera, the more sky the surface "
             "holds and the cleaner the symmetry."},
            {"icon": "🎯", "text": "Put the horizon dead centre "
             "for the mirror shot, then take one off-centre frame "
             "as insurance — symmetry is striking until it is "
             "the only shot you brought home."},
            {"icon": "🌬️", "text": "Shoot in the lulls: watch the "
             "surface, not the sky, and fire when a gust dies — "
             "calm arrives in patches a few seconds long."},
            {"icon": "🧦", "text": "Mind the bank — damp grass and "
             "mud at the edge are where the best angle and the "
             "wettest shoes both live."}]
    if storm_veto and level in ("promising", "possible"):
        headline = ("🪞 Mirror-water coach stands down tonight — "
                    "the thunderstorm veto wins; no waterside "
                    "lingering. " + headline)
        actions = []
    return {"level": level, "surface": surface,
            "headline": headline, "detail": detail,
            "actions": actions, "rows": rows,
            "calmest_time": calm["time"],
            "calmest_effective_kmh": eff, "beaufort": beaufort,
            "waterside_spot": waterside, "method": method}

def cloud_drift_watch(h, i, az, low, mid, high, score,
                      storm_veto=False):
    """Cloud traffic: where tonight's canvas is coming from, and how
    fast the scene rewrites itself.

    The score reads cloud cover as a still photograph, but the sky is
    traffic. The mid/high canvas rides roughly the 500 hPa steering
    wind (~5.5 km up) and the low lid roughly the 850 hPa wind
    (~1.5 km), so the agent reports both layers' drift, how many
    kilometres of canvas cross the sunset point in the half hour
    around sunset, and — the part nobody checks — whether your
    upstream sky is visible: if the canvas blows in from behind you,
    the clouds overhead now are the sunset's next act and you can
    preview them; if it blows in from beyond the sunset horizon, the
    next act is offstage and the re-check matters more. Fast low
    cloud means gaps sweep through and patience pays; a parked lid
    means it does not. Steering winds are a proxy, not a promise:
    real clouds also grow and dissolve in place, and the method line
    says so. Missing pressure-level data reports 'unknown'."""
    def at(name):
        series = h.get(name) or []
        return series[i] if i < len(series) else None
    def layer(speed_name, dir_name, label, height):
        speed, frm = at(speed_name), at(dir_name)
        if speed is None or frm is None:
            return None
        frm = round(frm) % 360
        move = (frm + 180) % 360
        return {"label": label, "height": height,
                "from_degrees": frm,
                "from_compass": COMPASS8[round(frm / 45) % 8],
                "move_degrees": move,
                "move_compass": COMPASS8[round(move / 45) % 8],
                "speed_kmh": round(speed),
                "km_per_30min": round(speed / 2)}
    canvas = layer("wind_speed_500hPa", "wind_direction_500hPa",
                   "mid/high canvas", "~5.5 km (500 hPa)")
    low_layer = layer("wind_speed_850hPa", "wind_direction_850hPa",
                      "low cloud", "~1.5 km (850 hPa)")
    method = ("500 hPa wind steers the mid/high canvas, 850 hPa the "
              "low lid (Open-Meteo pressure levels, sunset hour); "
              "clouds also grow and dissolve in place, so drift is "
              "the traffic flow, not a timetable for any one cloud")
    if canvas is None or low_layer is None:
        return {"level": "unknown", "canvas": canvas,
                "low_layer": low_layer,
                "headline": ("🌀 Cloud traffic: no pressure-level "
                             "wind in this forecast, so I will not "
                             "guess where the canvas is heading."),
                "detail": ("The cover percentages still stand; only "
                           "the drift read is missing tonight."),
                "actions": [], "method": method}
    speed = canvas["speed_kmh"]
    # 500 hPa winds live in the jet stream's neighbourhood, so the
    # bands sit higher than surface-wind intuition: 70 km/h aloft is
    # an ordinary day, 90+ is genuinely fast traffic.
    pace = ("fast" if speed >= 90 else "brisk" if speed >= 55
            else "steady" if speed >= 30 else "slow")
    interval = {"fast": "1–2 s", "brisk": "2–3 s",
                "steady": "3–5 s", "slow": "5–10 s"}[pace]
    # Upstream: the direction the canvas arrives from, vs the sunset.
    upstream = canvas["from_degrees"]
    gap = abs((upstream - az + 180) % 360 - 180)
    if gap >= 120:
        upstream_kind = "visible"
        upstream_note = (f"your upstream sky is behind/above you — "
                         f"the canvas overhead toward "
                         f"{upstream}° {canvas['from_compass']} now "
                         f"is roughly what reaches the sunset point "
                         f"next, so preview it before you commit")
    elif gap <= 60:
        upstream_kind = "beyond_horizon"
        upstream_note = (f"your upstream sky is beyond the sunset "
                         f"horizon toward {upstream}° "
                         f"{canvas['from_compass']} — the next act "
                         f"is offstage, so trust the re-check more "
                         f"than the sky at arrival")
    else:
        upstream_kind = "side"
        upstream_note = (f"your upstream sky is off to the side "
                         f"toward {upstream}° "
                         f"{canvas['from_compass']} — glance that "
                         f"way to preview what is coming")
    shear = abs((canvas["move_degrees"] - low_layer["move_degrees"]
                 + 180) % 360 - 180)
    lid_fast = low >= 50 and low_layer["speed_kmh"] >= 50
    lid_parked = low >= 50 and low_layer["speed_kmh"] < 25
    level = ("fast" if pace == "fast" or lid_fast
             else "notable" if pace == "brisk" or shear >= 60
             or lid_parked else "calm")
    headline = (f"The canvas is {pace} traffic: mid/high cloud "
                f"drifts toward {canvas['move_degrees']}° "
                f"{canvas['move_compass']} at {speed} km/h — about "
                f"{canvas['km_per_30min']} km of sky crosses the "
                f"sunset point in the half hour around sunset, and "
                f"{upstream_note}.")
    if lid_fast:
        headline += (f" The low lid ({low}%) is also moving at "
                     f"{low_layer['speed_kmh']} km/h, so gaps sweep "
                     f"through — if the disc is hidden on arrival, "
                     f"wait rather than leave.")
    elif lid_parked:
        headline += (f" The low lid ({low}%) is barely moving "
                     f"({low_layer['speed_kmh']} km/h) — a parked "
                     f"lid rarely opens a gap, so do not wait on "
                     f"one.")
    detail = (f"Low cloud steers toward "
              f"{low_layer['move_degrees']}° "
              f"{low_layer['move_compass']} at "
              f"{low_layer['speed_kmh']} km/h"
              + (f"; the layers cross at {shear}°, so the texture "
                 f"keeps rearranging itself." if shear >= 60
                 else ".")
              + f" Timelapse tonight: {interval} intervals match "
                f"this drift — faster traffic, shorter interval.")
    actions = [
        {"icon": "🌀", "text": (f"Read the upstream sky toward "
                               f"{upstream}° "
                               f"{canvas['from_compass']} on "
                               f"arrival — that is your preview, or "
                               f"your blind spot.")},
        {"icon": "⏱️", "text": (f"Timelapse at {interval} intervals; "
                                f"at {speed} km/h the canvas "
                                f"rewrites itself "
                                + ("minute to minute — keep "
                                   "shooting through peak glow."
                                   if pace in ("fast", "brisk")
                                   else "slowly — what you frame on "
                                        "arrival is close to what "
                                        "you get."))},
    ]
    if lid_fast:
        actions.append({"icon": "🕳️", "text": (
            "Fast low cloud: a hidden disc can clear in minutes — "
            "stay framed and let the gap come to you.")})
    elif lid_parked:
        actions.append({"icon": "🧱", "text": (
            "Parked low lid: shoot the colour above it or the "
            "foreground instead of waiting for a gap that is not "
            "coming.")})
    if storm_veto:
        headline = ("🌀 Cloud traffic stands down tonight — the "
                    "thunderstorm veto wins; the drift read is here "
                    "for the next clear evening. " + headline)
    return {"level": level, "pace": pace, "canvas": canvas,
            "low_layer": low_layer,
            "upstream": {"degrees": upstream,
                         "compass": canvas["from_compass"],
                         "kind": upstream_kind,
                         "note": upstream_note},
            "shear_degrees": shear,
            "timelapse_interval": interval,
            "headline": headline, "detail": detail,
            "actions": actions, "method": method}

# Brightest naked-eye stars: name, constellation, RA deg, Dec deg, mag.
_BRIGHT_STARS = [
    ("Sirius", "Canis Major", 101.287, -16.716, -1.46),
    ("Canopus", "Carina", 95.988, -52.696, -0.74),
    ("Arcturus", "Boötes", 213.915, 19.182, -0.05),
    ("Vega", "Lyra", 279.235, 38.784, 0.03),
    ("Capella", "Auriga", 79.172, 45.998, 0.08),
    ("Rigel", "Orion", 78.634, -8.202, 0.13),
    ("Procyon", "Canis Minor", 114.825, 5.225, 0.34),
    ("Betelgeuse", "Orion", 88.793, 7.407, 0.42),
    ("Altair", "Aquila", 297.696, 8.868, 0.76),
    ("Aldebaran", "Taurus", 68.980, 16.509, 0.86),
    ("Antares", "Scorpius", 247.352, -26.432, 0.96),
    ("Spica", "Virgo", 201.298, -11.161, 0.97),
    ("Pollux", "Gemini", 116.329, 28.026, 1.14),
    ("Fomalhaut", "Piscis Austrinus", 344.413, -29.622, 1.16),
    ("Deneb", "Cygnus", 310.358, 45.280, 1.25),
    ("Regulus", "Leo", 152.093, 11.967, 1.35),
    ("Castor", "Gemini", 113.650, 31.888, 1.58),
    ("Polaris", "Ursa Minor", 37.954, 89.264, 1.98),
]

def first_stars_watch(sunset_dt, lat, lon, low, mid, high, vis,
                      twilight, moon, score, storm_veto=False):
    """First stars: which bright star punches through the afterglow first?

    Planets get a card, the dark sky gets a score, but nobody names the
    first star — the small ceremony that ends golden hour. The agent
    places eighteen brightest naked-eye stars by sidereal time (no
    extra API), then scans dusk in 5-minute steps: a star counts as
    'out' when it stands above 8 degrees and its magnitude beats a
    limiting magnitude that deepens with twilight (about mag 1 at civil
    dusk, 3.5 at nautical, 5.5 at astronomical), docked for moonlight,
    haze and low-altitude extinction. Cloud is the honest gate: under a
    sealed sky the geometry still runs but the call says you will not
    see it. White nights, where twilight never deepens, report that
    instead of inventing a first star."""
    phases = {p["key"]: p["minutes_from_sunset"]
              for p in (twilight or {}).get("phases", [])}
    civil, nautical, astro = (phases.get("civil_dusk"),
                              phases.get("nautical_dusk"),
                              phases.get("astronomical_dusk"))
    cloud = round(100 * (1 - (1 - low / 100) * (1 - mid / 100)
                         * (1 - high / 100)))
    illum = (moon or {}).get("illumination_pct") or 0
    method = ("eighteen brightest stars placed by sidereal time; "
              "scanned every 5 min from sunset, a star is 'out' above "
              "8° once its magnitude beats the twilight limiting "
              "magnitude (≈1 civil dusk, ≈3.5 nautical, ≈5.5 "
              "astronomical), docked for moonlight, haze and "
              "low-altitude extinction. Times are ±10 min — eyes, "
              "streetlights and thin cloud move them; city skies run "
              "later than the number")
    base = {"cloud_pct": cloud, "moon_illumination_pct": illum,
            "method": method, "stars": [], "first": None}
    if civil is None:
        return {**base, "level": "low",
                "headline": "⭐ No first star tonight — twilight never "
                            "deepens past civil dusk here, so the sky "
                            "stays too bright for stars.",
                "detail": "White-night geometry: the sun never sinks "
                          "6° below the horizon, and even Sirius needs "
                          "a darker sky than that.",
                "actions": []}
    anchors = [(0, -2.0), (civil, 1.0)]
    if nautical is not None:
        anchors.append((nautical, 3.5))
    if astro is not None:
        anchors += [(astro, 5.5), (astro + 60, 6.0)]
    else:
        anchors.append((civil + 120, 2.5))
    def limit_mag(mins):
        if mins <= anchors[0][0]:
            return anchors[0][1]
        for (m0, l0), (m1, l1) in zip(anchors, anchors[1:]):
            if mins <= m1:
                return l0 + (l1 - l0) * (mins - m0) / max(1, m1 - m0)
        return anchors[-1][1]
    moon_dock = 0.7 * illum / 100
    haze_dock = 0.6 if vis < 5 else 0.3 if vis < 10 else 0.0
    end_min = (astro + 30) if astro is not None else civil + 120
    found = []
    for name, constel, ra, dec, mag in _BRIGHT_STARS:
        for mins in range(0, int(end_min) + 1, 5):
            dt = sunset_dt + timedelta(minutes=mins)
            alt, az = _radec_altaz(ra, dec, dt, lat, lon)
            if alt < 8:
                continue
            eff_mag = mag + (0.5 if alt < 15 else 0.0)
            if eff_mag <= limit_mag(mins) - moon_dock - haze_dock:
                found.append({
                    "name": name, "constellation": constel,
                    "magnitude": mag, "appears_at": f"{dt:%H:%M}",
                    "minutes_after_sunset": mins,
                    "altitude_deg": round(alt),
                    "azimuth_deg": round(az) % 360,
                    "compass": COMPASS8[round(az / 45) % 8]})
                break
    found.sort(key=lambda x: (x["minutes_after_sunset"],
                              x["magnitude"]))
    stars = found[:5]
    base["stars"] = stars
    if not stars:
        return {**base, "level": "low",
                "headline": "⭐ No bright star clears the horizon "
                            "tonight before true night — the first "
                            "stars are below your skyline.",
                "detail": "Geometry, not cloud: none of the eighteen "
                          "brightest stands above 8° while it is dark "
                          "enough to see it.",
                "actions": []}
    first = stars[0]
    base["first"] = first["name"]
    sealed = cloud >= 85
    if sealed:
        level = "watch"
    elif nautical is not None and \
            first["minutes_after_sunset"] <= nautical and cloud <= 60:
        level = "promising"
    elif cloud <= 75:
        level = "possible"
    else:
        level = "watch"
    where = (f"{first['name']} ({first['constellation']}) around "
             f"{first['appears_at']}, ≈{first['altitude_deg']}° up "
             f"facing {first['azimuth_deg']}° {first['compass']}")
    if level == "promising":
        headline = (f"⭐ First star tonight: {where} — watch it punch "
                    f"through the afterglow before the colour is even "
                    f"gone.")
    elif level == "possible":
        headline = (f"⭐ First star likely {where} — give your eyes "
                    f"the dark and it should be there.")
    elif sealed:
        headline = (f"⭐ First star hidden tonight — {where} on "
                    f"paper, but {cloud}% combined cloud seals the "
                    f"sky; geometry cannot beat a lid.")
    else:
        headline = (f"⭐ First star doubtful — {where}, but {cloud}% "
                    f"combined cloud will likely swallow it.")
    runners = "; ".join(
        f"{x['name']} ~{x['appears_at']} facing {x['azimuth_deg']}° "
        f"{x['compass']}" for x in stars[1:])
    detail = (f"Why: combined cloud {cloud}%, moon {illum}% lit"
              + (f", visibility {round(vis)} km" if vis else "")
              + (f". Then: {runners}." if runners else ".")
              + " A star near the sunset glow needs a darker sky "
                "than the same star opposite it — the scan already "
                "charges for altitude, not for which way the glow "
                "sits, so treat glow-side times as optimistic.")
    actions = []
    if level in ("promising", "possible") and not storm_veto:
        actions = [
            {"icon": "⭐", "text": f"Face {first['azimuth_deg']}° "
             f"{first['compass']} from about {first['appears_at']} "
             f"and look ≈{first['altitude_deg']}° up — roughly "
             f"{max(1, round(first['altitude_deg'] / 10))} fist(s) "
             f"above the horizon."},
            {"icon": "👁️", "text": "Dark-adapt on purpose: phone "
             "face-down for the last ten minutes of colour and the "
             "first star arrives minutes earlier for you."},
            {"icon": "📸", "text": "Blue-hour frame: one star over "
             "the last band of colour is the shot — tripod or a "
             "wall, 2–4 s, and let the foreground go black."}]
    if storm_veto and level in ("promising", "possible"):
        headline = ("⭐ First-stars coach stands down tonight — the "
                    "thunderstorm veto wins; watch from indoors. "
                    + headline)
        actions = []
    return {**base, "level": level, "headline": headline,
            "detail": detail, "actions": actions}

def score_day(w, aqi, di, lat=LAT, tz=TZ, lon=LON):
    sunset = w["daily"]["sunset"][di]
    day = sunset[:10]
    hour = int(sunset[11:13])
    h = w["hourly"]
    i = di * 24 + hour
    low = h["cloud_cover_low"][i] or 0
    mid = h["cloud_cover_mid"][i] or 0
    high = h["cloud_cover_high"][i] or 0
    low_before = h["cloud_cover_low"][max(0, i - 2)] or 0
    vis = (h["visibility"][i] or 0) / 1000
    rain = h["precipitation_probability"][i] or 0
    temp = h["apparent_temperature"][i]
    wind = h["wind_speed_10m"][i] or 0
    _dirs = h.get("wind_direction_10m") or []
    _gusts = h.get("wind_gusts_10m") or []
    wind_dir = _dirs[i] if i < len(_dirs) else None
    wind_gust = _gusts[i] if i < len(_gusts) else None
    mh = max(mid, high)
    parts = _score_parts(mh, low, rain, vis, low_before)
    score = _score_total(parts, low, rain)
    storm = storm_watch(h, i)
    if storm["veto"]:
        storm["sky_score_before_cap"] = score
        storm["cap_applied"] = score > 39
        score = min(score, 39)
    hourly_window = []
    for j in range(max(di * 24, i - 3), min(di * 24 + 24, i + 2)):
        hourly_window.append({
            "time": h["time"][j][11:16],
            "low": h["cloud_cover_low"][j] or 0,
            "mid": h["cloud_cover_mid"][j] or 0,
            "high": h["cloud_cover_high"][j] or 0,
            "rain_probability": h["precipitation_probability"][j] or 0,
            "weather_code": (h.get("weather_code") or [None] * (j + 1))[j]
                            if j < len(h.get("weather_code") or []) else None,
            "thunderstorm": ((h.get("weather_code") or [None] * (j + 1))[j]
                             in STORM_CODES
                             if j < len(h.get("weather_code") or [])
                             else False),
            "is_sunset_hour": j == i,
        })
    d = date.fromisoformat(day)
    az = sunset_azimuth(d, lat)
    phrase, phrase_quiz = phrase_for_date(d)
    a = aqi.get(f"{day}T{hour:02d}:00", (None, None))
    spot, spot_reason = choose_spot(score, wind, rain, a[0], vis)
    sunset_dt = datetime.fromisoformat(sunset).replace(tzinfo=tz)
    sunrise_dt = datetime.fromisoformat(w["daily"]["sunrise"][di]).replace(tzinfo=tz)
    peak = peak_glow(h, i, sunset_dt, score)
    best_start = sunset_dt - timedelta(minutes=17)
    # The window must not close before the predicted peak-glow window does.
    best_end = sunset_dt + timedelta(minutes=max(18, peak["window_end_offset"]))
    leave = best_start - timedelta(minutes=spot[2] + 10)
    arrive = best_start - timedelta(minutes=10)
    # Honest uncertainty: how much the cloud layers swing across the hours
    # around sunset decides how wide the score's error bar is. A steady sky
    # earns a tight ±; a fast-changing one admits it could go either way.
    lows = [x["low"] for x in hourly_window] or [low]
    mhs = [max(x["mid"], x["high"]) for x in hourly_window] or [mh]
    low_swing, mh_swing = max(lows) - min(lows), max(mhs) - min(mhs)
    plus_minus = max(5, min(20, round(5 + low_swing / 4 + mh_swing / 6
                                      + (3 if rain >= 40 else 0))))
    confidence = {
        "level": "high" if plus_minus <= 8 else "medium" if plus_minus <= 13 else "low",
        "plus_minus": plus_minus,
        "low_swing": low_swing, "mid_high_swing": mh_swing,
        "reason": (f"low cloud swings {min(lows)}%→{max(lows)}% around sunset, "
                   "so this could still go either way" if low_swing >= 30 else
                   "cloud layers look steady around sunset" if plus_minus <= 8 else
                   "some movement in the cloud layers around sunset"),
    }
    recheck = sunset_dt - timedelta(minutes=60)
    twilight = twilight_times(d, lat, sunset_dt)
    # Dawn patrol: score this day's sunrise with the exact same formula, so
    # tonight's sunset can be weighed against tomorrow morning's sunrise.
    sr_hour = int(w["daily"]["sunrise"][di][11:13])
    si = min(di * 24 + sr_hour, len(h["time"]) - 1)
    sr_low = h["cloud_cover_low"][si] or 0
    sr_mh = max(h["cloud_cover_mid"][si] or 0, h["cloud_cover_high"][si] or 0)
    sr_rain = h["precipitation_probability"][si] or 0
    sr_vis = (h["visibility"][si] or 0) / 1000
    sr_low_before = h["cloud_cover_low"][max(0, si - 2)] or 0
    sr_score = _score_total(_score_parts(sr_mh, sr_low, sr_rain, sr_vis,
                                         sr_low_before), sr_low, sr_rain)
    sr_storm = storm_watch(h, si, event="sunrise")
    if sr_storm["veto"]:
        sr_storm["sky_score_before_cap"] = sr_score
        sr_storm["cap_applied"] = sr_score > 39
        sr_score = min(sr_score, 39)
    sr_az = sunrise_azimuth(d, lat)
    dawn_start = sunrise_dt - timedelta(minutes=18)
    dawn_leave = dawn_start - timedelta(minutes=spot[2] + 10)
    rainbow = rainbow_watch(h, i, sunset_dt, az, low, vis)
    _rw = ride_wind(wind, wind_dir, wind_gust, az, spot[2])
    dawn = {"date": day, "sunrise": w["daily"]["sunrise"][di][11:16],
            "score": sr_score, "compass_degrees": sr_az,
            "compass": COMPASS8[round(sr_az / 45) % 8],
            "compass_zh": COMPASS8_ZH[round(sr_az / 45) % 8],
            "clouds": {"low": sr_low, "mid_high": sr_mh},
            "rain_probability": sr_rain, "visibility_km": round(sr_vis, 1),
            "best_window": f"{dawn_start:%H:%M}–{sunrise_dt + timedelta(minutes=17):%H:%M}",
            "storm": sr_storm,
            "leave_by": f"{dawn_leave:%H:%M}",
            "alarm": f"{dawn_leave - timedelta(minutes=20):%H:%M}"}
    if score >= 40:
        plan = [
            {"time": f"{leave:%H:%M}", "icon": "🚲",
             "text": f"Leave for {spot[0]} ({spot[2]} min ride)"},
            {"time": f"{arrive:%H:%M}", "icon": "📍",
             "text": f"Arrive, face {az}° {COMPASS8[round(az / 45) % 8]}, practise today's phrase"},
            {"time": f"{best_start:%H:%M}", "icon": "🌇",
             "text": "Golden hour begins — best light from here"},
            {"time": sunset[11:16], "icon": "☀️", "text": "Sunset"},
            {"time": f"{best_end:%H:%M}", "icon": "🏠",
             "text": "Afterglow fades — head home"},
        ]
    else:
        plan = [
            {"time": f"{best_start:%H:%M}", "icon": "🪟",
             "text": f"Skip the ride; glance {az}° {COMPASS8[round(az / 45) % 8]} from a window"},
            {"time": sunset[11:16], "icon": "☀️", "text": "Sunset — save the trip for a better sky"},
        ]
    if rainbow["chance_pct"] >= 25:
        step = {"time": rainbow["check_window"].split("–")[0], "icon": "🌈",
                "text": (f"Turn around: rainbow watch facing "
                         f"{rainbow['look_degrees']}° {rainbow['look_compass']} "
                         f"({rainbow['chance_pct']}% chance)")}
        at = next((k for k, s_ in enumerate(plan)
                   if s_["time"] > step["time"]), len(plan))
        plan.insert(at, step)
    _trigger = decision_trigger(score, mh, low, rain, vis, low_before,
                                f"{recheck:%H:%M}",
                                storm_veto=storm["veto"])
    _moon = moon_tonight(sunset_dt, lat, low, mid, vis, twilight)
    _ride_home = ride_home(h, i, sunset_dt, best_end, spot, score,
                           twilight, _rw, _moon)
    _fog_frost = fog_frost_watch(h, i, sunset_dt, score)
    _glare = glare_coach(d, lat, sunset_dt, leave, arrive, az, low, mid,
                         high, vis, score, storm_veto=storm["veto"])
    _temps = h.get("temperature_2m") or []
    _ground = ground_watch(h, di, i, score, az,
                           _temps[i] if i < len(_temps) else None, wind)
    _meteor = meteor_watch(h, di, d, lat, twilight, _moon,
                           storm_veto=storm["veto"])
    _snow = snow_watch(h, di, i, score, az, storm_veto=storm["veto"])
    _baro = barometer_watch(h, i, score, storm_veto=storm["veto"])
    _uv = uv_watch(h, di, i, leave, sunset_dt, score,
                   storm_veto=storm["veto"])
    _thermal = thermal_watch(h, di, i, leave, sunset_dt, best_end,
                             score, ride_minutes=spot[2],
                             storm_veto=storm["veto"])
    _daylight = daylight_watch(w, di, d, lat, sunrise_dt, sunset_dt,
                               twilight)
    _optical = optical_watch(sunset_dt, az, low, mid, high, vis, score,
                             twilight=twilight, storm_veto=storm["veto"])
    _disc = sun_disc_watch(d, lat, sunset_dt, az, low, mid, high, vis,
                           score, aqi_value=a[0],
                           storm_veto=storm["veto"])
    if _disc["level"] == "promising" and score >= 40 \
            and not storm["veto"]:
        step = {"time": _disc["first_contact"][:5], "icon": "🟢",
                "text": (f"Disc touches the horizon — last sliver "
                         f"{_disc['last_sliver']}, green-flash chance "
                         f"≈{_disc['green_flash_chance_pct']}%")}
        at = next((k for k, s_ in enumerate(plan)
                   if s_["time"] > step["time"]), len(plan))
        plan.insert(at, step)
    _aurora = aurora_watch(w.get("_kp"), lat, lon, sunset_dt, twilight,
                           _moon,
                           night_cloud_pct=_meteor.get("night_cloud_pct"),
                           storm_veto=storm["veto"])
    _planets = planet_watch(sunset_dt, lat, lon, low, mid, high, vis,
                            score, twilight=twilight, moon=_moon,
                            storm_veto=storm["veto"])
    if _planets["level"] == "promising" and score >= 40 \
            and not storm["veto"]:
        _best_pl = next(pl for pl in _planets["planets"]
                        if pl["name"] == _planets["best"])
        step = {"time": _planets["dusk_time"], "icon": "🪐",
                "text": (f"Planet watch: {_best_pl['name']} "
                         f"≈{_best_pl['altitude_deg']}° up facing "
                         f"{_best_pl['azimuth_deg']}° "
                         f"{_best_pl['compass']} — stay past the "
                         "afterglow")}
        at = next((k for k, s_ in enumerate(plan)
                   if s_["time"] > step["time"]), len(plan))
        plan.insert(at, step)
    _dark = dark_sky_watch(h, di, sunset_dt, lat, lon, low, mid, high,
                           vis, twilight, _moon,
                           storm_veto=storm["veto"])
    _moonrise = moonrise_watch(sunset_dt, lat, lon, az, low, mid, _moon,
                               score, storm_veto=storm["veto"])
    _decl = compass_declination(lat, lon, az)
    _horizon = horizon_watch(d, lat, sunset_dt, az, score, peak,
                             storm_veto=storm["veto"])
    _drift = cloud_drift_watch(h, i, az, low, mid, high, score,
                               storm_veto=storm["veto"])
    _dew = lens_dew_watch(h, i, score, storm_veto=storm["veto"])
    _smoke = smoke_haze_watch(w.get("_aerosol"), day, hour, score,
                              a[0], a[1], vis,
                              storm_veto=storm["veto"], day_index=di)
    _mirror = mirror_watch(h, i, score, rain, spot[0],
                           storm_veto=storm["veto"])
    _stars = first_stars_watch(sunset_dt, lat, lon, low, mid, high,
                               vis, twilight, _moon, score,
                               storm_veto=storm["veto"])
    if _stars["level"] == "promising" and score >= 40 \
            and not storm["veto"] and _stars["stars"]:
        _fs = _stars["stars"][0]
        step = {"time": _fs["appears_at"], "icon": "⭐",
                "text": (f"First star: {_fs['name']} "
                         f"≈{_fs['altitude_deg']}° up facing "
                         f"{_fs['azimuth_deg']}° {_fs['compass']} — "
                         f"the afterglow's last act")}
        at = next((k for k, s_ in enumerate(plan)
                   if s_["time"] > step["time"]), len(plan))
        plan.insert(at, step)
    if _mirror["level"] == "promising" and not storm["veto"]:
        step = {"time": sunset[11:16], "icon": "🪞",
                "text": ("Mirror water — get low at the edge and "
                         "shoot the doubled sky in the lulls "
                         f"(calmest ~{_mirror['calmest_time']})")}
        at = next((k for k, s_ in enumerate(plan)
                   if s_["time"] > step["time"]), len(plan))
        plan.insert(at, step)
    _iss = iss_watch(w.get("_iss_tle"), lat, lon, sunset_dt,
                     night_cloud_pct=_meteor.get("night_cloud_pct"),
                     storm_veto=storm["veto"])
    if _iss["level"] in ("promising", "possible") \
            and not storm["veto"] and _iss["pass"]:
        _ip = _iss["pass"]
        step = {"time": _ip["visible_from"], "icon": "🛰️",
                "text": (f"ISS flyover — peaks {_ip['max_altitude_deg']}° "
                         f"up facing {_ip['peak_azimuth_deg']}° "
                         f"{_ip['peak_compass']} at {_ip['peak_at']}; "
                         f"be out a few minutes early")}
        at = next((k for k, s_ in enumerate(plan)
                   if s_["time"] > step["time"]), len(plan))
        plan.insert(at, step)
    if _moonrise["level"] in ("golden", "possible") and score >= 40 \
            and not storm["veto"] and _moonrise["moonrise"]:
        step = {"time": _moonrise["moonrise"], "icon": "🌕",
                "text": (f"Turn around: moonrise facing "
                         f"{_moonrise['moonrise_degrees']}° "
                         f"{_moonrise['moonrise_compass']} "
                         f"({_moonrise['illumination_pct']}% lit) — "
                         f"double golden hour")}
        at = next((k for k, s_ in enumerate(plan)
                   if s_["time"] > step["time"]), len(plan))
        plan.insert(at, step)
    if _dark["level"] == "promising" and score >= 40 \
            and not storm["veto"] and _dark["true_night_at"] \
            and _dark["true_night_at"] > sunset[11:16]:
        step = {"time": _dark["true_night_at"], "icon": "🔭",
                "text": (f"True night — dark-sky score "
                         f"{_dark['score']}/100, best window "
                         f"{_dark['best_window']}")}
        at = next((k for k, s_ in enumerate(plan)
                   if s_["time"] > step["time"]), len(plan))
        plan.insert(at, step)
    if _ride_home["applicable"]:
        step = {"time": _ride_home["back_by"], "icon": "🏡",
                "text": (f"Back home — {_ride_home['ride_minutes']} min "
                         f"ride, {_ride_home['darkness_arrive']}")}
        at = next((k for k, s_ in enumerate(plan)
                   if s_["time"] > step["time"]), len(plan))
        plan.insert(at, step)
    return {
        "date": day, "sunset": sunset[11:16], "sunrise": w["daily"]["sunrise"][di][11:16],
        "compass_degrees": az, "compass": COMPASS8[round(az / 45) % 8],
        "compass_zh": COMPASS8_ZH[round(az / 45) % 8],
        "score": score, "score_parts": parts,
        "verdict": ("worth the trip" if score >= 80 else "worth a look" if score >= 60
                    else "only if passing by" if score >= 40 else "stay home"),
        "verdict_zh": ("值得专程去" if score >= 80 else "值得一看" if score >= 60
                       else "顺路看看" if score >= 40 else "不必出门"),
        "fire_cloud": "high" if score >= 75 and 25 <= mh <= 65 and low <= 20 else
                      "medium" if score >= 55 else "low",
        "clouds": {"low": low, "mid": mid, "high": high},
        "hourly_window": hourly_window,
        "visibility_km": round(vis, 1), "rain_probability": rain,
        "feels_like_c": round(temp) if temp is not None else None,
        "wind_kmh": round(wind),
        "us_aqi": a[0], "pm2_5": a[1],
        "aqi_label": (None if a[0] is None else "good" if a[0] <= 50 else "moderate" if a[0] <= 100
                      else "unhealthy for sensitive groups" if a[0] <= 150 else "unhealthy"),
        "best_window": f"{best_start:%H:%M}–{best_end:%H:%M}",
        "best_start_iso": best_start.isoformat(), "best_end_iso": best_end.isoformat(),
        "leave_iso": leave.isoformat(), "sunset_iso": sunset_dt.isoformat(),
        "sunrise_iso": sunrise_dt.isoformat(),
        "leave_by": f"{leave:%H:%M}", "arrive_by": f"{arrive:%H:%M}", "plan": plan,
        "confidence": confidence, "recheck_at": f"{recheck:%H:%M}",
        "twilight": twilight, "dawn": dawn,
        "moon": _moon,
        "palette": palette(score, low, mid, high, a[0], vis),
        "colour_clock": colour_clock(d, lat, sunset_dt, score, low, mid,
                                     high, peak),
        "storm": storm,
        "what_if": what_if(score, mh, low, rain, vis, low_before,
                           storm_veto=storm["veto"]),
        "decision_trigger": _trigger,
        "contingency": contingency_plan(
            score, _trigger, rainbow, _moon, spot[0], f"{leave:%H:%M}",
            peak, az, f"{best_start:%H:%M}–{best_end:%H:%M}", storm=storm),
        "model_check": model_check(w, f"{day}T{hour:02d}:00", score, rain,
                                   vis, low_before, f"{recheck:%H:%M}",
                                   storm_veto=storm["veto"]),
        "recheck_iso": recheck.isoformat(),
        "spot": {"name": spot[0], "name_zh": spot[1], "ride_minutes": spot[2],
                 "reason": spot_reason},
        "spot_options": spot_options(score, wind, rain, a[0], vis, spot),
        "ride_wind": _rw, "ride_home": _ride_home, "fog_frost": _fog_frost,
        "glare": _glare, "ground": _ground, "meteor": _meteor,
        "aurora": _aurora, "snow": _snow, "barometer": _baro,
        "uv": _uv, "thermal": _thermal, "daylight": _daylight,
        "optical": _optical, "sun_disc": _disc, "planets": _planets,
        "dark_sky": _dark, "moonrise": _moonrise,
        "compass_declination": _decl, "horizon": _horizon,
        "cloud_drift": _drift, "lens_dew": _dew, "smoke_haze": _smoke,
        "mirror": _mirror, "first_stars": _stars,
        "iss": _iss,
        "peak_glow": peak, "rainbow": rainbow,
        "camera": (_cam := camera_coach(score, low, mid, high, vis, a[0], peak)),
        "long_exposure": long_exposure_coach(_cam, score, peak, storm_veto=storm["veto"]),
        "shadow": shadow_coach(d, lat, sunset_dt, az, low, mid, high,
                               score, peak, storm_veto=storm["veto"]),
        "time_budget": time_budget_options(score, spot, sunset_dt, best_start, best_end, az),
        "phrase": phrase, "phrase_quiz": phrase_quiz,
    }

def briefing(t, day_index=0):
    """The whole evening in one spoken breath (~25 seconds).

    Every module on the page earns its place, but nobody reads twelve
    cards with their shoes on. The agent compresses its own call into
    the sentences it would say out loud: decision, when to leave and
    where, the minute that matters, the one risk worth naming, and
    the phrase for the ride. Built only from fields the day already
    computed — no extra API call — and honest on a stay-home evening
    (it says stay home, it does not sell the trip)."""
    score = t["score"]
    storm = t.get("storm") or {}
    decision = ("SKIP" if storm.get("veto") else
                "GO" if score >= 60 else "MAYBE" if score >= 40 else "SKIP")
    # The briefing is generated for every day of the week, and after
    # tonight's window the page auto-previews tomorrow — so it must
    # name the evening it actually describes, not always "tonight".
    if day_index == 0:
        when, when_low = "Tonight", "tonight"
        day_poss, next_low = "today's", "tomorrow"
    elif day_index == 1:
        when, when_low = "Tomorrow evening", "tomorrow evening"
        day_poss, next_low = "tomorrow's", "the evening after"
    else:
        weekday = datetime.strptime(t["date"], "%Y-%m-%d").strftime("%A")
        when = when_low = f"{weekday} evening"
        day_poss, next_low = "that day's", "the evening after"
    when_poss = when_low + "'s"
    if storm.get("veto"):
        lead = (f"{when} is a SKIP, whatever the sky scores — "
                f"thunderstorms are forecast around sunset at "
                f"{t['sunset']}, and lightning outranks colour.")
    elif score >= 60:
        lead = (f"{when} is a GO: {score} out of 100, {t['verdict']}. "
                f"Leave by {t['leave_by']} for {t['spot']['name']}, and "
                f"face {t['compass_degrees']} degrees {t['compass']} "
                f"for the {t['sunset']} sunset.")
    elif score >= 40:
        lead = (f"{when} is a maybe: {score} out of 100, "
                f"{t['verdict']}. If you are passing {t['spot']['name']} "
                f"around {t['sunset']}, face {t['compass_degrees']} "
                f"degrees {t['compass']} — but do not make a special trip.")
    else:
        lead = (f"{when} is a SKIP: {score} out of 100. Save the ride; "
                f"a window glance toward {t['compass_degrees']} degrees "
                f"{t['compass']} at {t['sunset']} is all this sky earns.")
    peak = t.get("peak_glow") or {}
    middle = ""
    if score >= 40 and not storm.get("veto") and peak.get("peak_time"):
        middle = (f" The colour peaks at {peak['peak_time']}, so be "
                  f"framed before then and do not leave early.")
    risk = ""
    glare = t.get("glare") or {}
    fog = t.get("fog_frost") or {}
    ground = t.get("ground") or {}
    rainbow = t.get("rainbow") or {}
    meteor = t.get("meteor") or {}
    snow = t.get("snow") or {}
    if not storm.get("veto") and score >= 40:
        if snow.get("level") == "high":
            risk = (" One warning: snow and ice on the road — "
                    "brake early, corner upright, and the ride "
                    "home may be icier than the ride out.")
        elif glare.get("level") == "high":
            risk = (" One warning: you will ride into a low sun — "
                    "sunglasses on, front light early.")
        elif fog.get("level") == "high":
            risk = (" One warning: fog or frost may form after dark — "
                    "lights on and brake early on the way home.")
        elif (t.get("barometer") or {}).get("trend") == "falling_fast" \
                and score >= 60:
            risk = (" And the barometer is falling fast — a front is "
                    f"coming, so {when_low} is the sky to take; "
                    f"{next_low} likely worse.")
        elif ground.get("state") == "puddles":
            risk = (f" Bonus: {day_poss} rain left puddles — shoot the "
                    "reflection with your phone just above the water.")
        elif rainbow.get("chance_pct", 0) >= 25:
            risk = (f" And turn around once: a {rainbow['chance_pct']} "
                    f"percent rainbow chance facing "
                    f"{rainbow['look_degrees']} degrees "
                    f"{rainbow['look_compass']}.")
        elif (t.get("optical") or {}).get("level") == "promising":
            _op = t["optical"]
            risk = (f" And do not only face the sun: {_op['best_name']} "
                    f"is promising {when_low}, about {_op['chance_pct']} "
                    f"percent.")
        elif (t.get("sun_disc") or {}).get("level") == "promising":
            _sd = t["sun_disc"]
            risk = (f" And watch the last sliver at "
                    f"{_sd['last_sliver']} — a green flash is "
                    f"possible {when_low}, about "
                    f"{_sd['green_flash_chance_pct']} percent.")
        elif (t.get("planets") or {}).get("level") == "promising":
            _pl = t["planets"]
            risk = (f" And stay past the afterglow for "
                    f"{_pl['best']}, {when_poss} planet.")
        elif (t.get("first_stars") or {}).get("level") == "promising":
            _fs = t["first_stars"]["stars"][0]
            risk = (f" And stay for the first star: {_fs['name']} "
                    f"around {_fs['appears_at']} facing "
                    f"{_fs['azimuth_deg']} degrees {_fs['compass']}.")
        elif (t.get("moonrise") or {}).get("level") == "golden":
            _mr = t["moonrise"]
            risk = (f" And it is a double golden hour: turn around at "
                    f"{_mr['moonrise']} for the moonrise facing "
                    f"{_mr['moonrise_degrees']} degrees "
                    f"{_mr['moonrise_compass']}.")
        elif meteor.get("level") in ("promising", "possible"):
            risk = (" Stay out after the afterglow if you can — "
                    f"meteors are on {when_low}.")
        elif (t.get("aurora") or {}).get("level") in ("promising", "possible"):
            _au = t["aurora"]
            risk = (f" And after true night, face {_au['look_degrees']} "
                    f"degrees {_au['look_compass']} — aurora is "
                    f"{_au['level']} {when_low}.")
        elif (t.get("iss") or {}).get("level") in ("promising", "possible"):
            _ip = t["iss"]["pass"]
            risk = (f" And look up at {_ip['peak_at']} — the space "
                    f"station flies over, {_ip['max_altitude_deg']} "
                    f"degrees up facing {_ip['peak_azimuth_deg']} "
                    f"degrees {_ip['peak_compass']}.")
        elif (t.get("dark_sky") or {}).get("level") == "promising":
            risk = (" And it is a real dark-sky night after true "
                    "night — stay out for the stars.")
    if not risk and not storm.get("veto") and score < 40 \
            and rainbow.get("chance_pct", 0) >= 25:
        risk = (f" One exception: a {rainbow['chance_pct']} percent "
                f"rainbow chance facing {rainbow['look_degrees']} "
                f"degrees {rainbow['look_compass']} — worth stepping "
                f"outside for.")
    elif not risk and not storm.get("veto") and score < 40 \
            and (t.get("optical") or {}).get("level") == "promising":
        _op = t["optical"]
        risk = (f" One exception: {_op['best_name']} is promising "
                f"{when_low} — a window glance may still pay off.")
    elif not risk and not storm.get("veto") and score < 40 \
            and (t.get("planets") or {}).get("level") == "promising":
        risk = (f" One exception: after dark, "
                f"{t['planets']['best']} is up — worth stepping "
                "outside for once the sky is dark.")
    elif not risk and not storm.get("veto") and score < 40 \
            and (t.get("barometer") or {}).get("trend") == "rising_fast":
        risk = (" But the barometer is rising fast — clearing air is "
                f"on its way, so {next_low} or dawn is the sky to save "
                "the ride for.")
    phrase = (t.get("phrase") or {}).get("en", "")
    tail = f" Your phrase for the ride: “{phrase}”" if phrase else ""
    text = lead + middle + risk + tail
    words = len(text.split())
    return {"decision": decision, "text": text,
            "seconds_est": max(8, round(words / 2.6)),
            "headline": (f"{decision} — the agent's call in "
                         f"~{max(8, round(words / 2.6))} seconds")}

def advice(t):
    out = []
    storm = t.get("storm") or {}
    if storm.get("veto"):
        out.append(storm["headline"] + " " + storm["detail"])
    elif storm.get("level") == "watch":
        out.append(storm["headline"])
    if t["score"] >= 60:
        out.append(f"Leave by {t['leave_by']} for {t['spot']['name']} ({t['spot']['ride_minutes']} min ride), face {t['compass_degrees']}° {t['compass']}.")
    elif t["score"] >= 40:
        out.append("Only worth it if you're already out — face "
                   f"{t['compass_degrees']}° {t['compass']} around {t['sunset']}.")
    else:
        out.append("Skip the trip today; save the ride for a better sky.")
    if t["us_aqi"] is not None and t["us_aqi"] > 100:
        out.append(f"Air is {t['aqi_label']} (US AQI {t['us_aqi']}) — keep the ride easy.")
    rb = t.get("rainbow") or {}
    if rb.get("chance_pct", 0) >= 25:
        out.append(f"🌈 {rb['headline']}: face {rb['look_degrees']}° "
                   f"{rb['look_compass']} with the sun at your back "
                   f"({rb['chance_pct']}% rainbow chance).")
    if t["rain_probability"] >= 20:
        out.append(f"Rain chance {t['rain_probability']}% — pack a light jacket.")
    if t["feels_like_c"] is not None:
        out.append("Dress warm, feels like %d°C." % t["feels_like_c"] if t["feels_like_c"] < 8
                   else "Feels like %d°C — a light layer is enough." % t["feels_like_c"]
                   if t["feels_like_c"] < 20 else "Feels like %d°C — bring water." % t["feels_like_c"])
    ff = t.get("fog_frost") or {}
    if ff.get("level") in ("high", "medium"):
        out.append(ff["headline"] + " " + ff["detail"])
    gl = t.get("glare") or {}
    if gl.get("level") in ("high", "medium"):
        out.append("🕶️ " + gl["headline"])
    gr = t.get("ground") or {}
    if gr.get("state") in ("puddles", "wet") and t["score"] >= 40:
        out.append(gr["headline"])
    me = t.get("meteor") or {}
    if me.get("level") in ("promising", "possible") and not storm.get("veto"):
        out.append(me["headline"])
    sn = t.get("snow") or {}
    if sn.get("level") in ("high", "medium") and not storm.get("veto"):
        out.append(sn["headline"])
    ba = t.get("barometer") or {}
    if ba.get("level") == "notable" and not storm.get("veto"):
        out.append(ba["headline"])
    op = t.get("optical") or {}
    if op.get("level") in ("promising", "possible") \
            and not storm.get("veto"):
        out.append(op["headline"])
    sd = t.get("sun_disc") or {}
    if sd.get("level") in ("promising", "possible") \
            and not storm.get("veto"):
        out.append(sd["headline"])
    pl = t.get("planets") or {}
    if pl.get("level") in ("promising", "possible") \
            and not storm.get("veto"):
        out.append(pl["headline"])
    dk = t.get("dark_sky") or {}
    if dk.get("level") in ("promising", "possible") \
            and not storm.get("veto"):
        out.append(dk["headline"])
    mr = t.get("moonrise") or {}
    if mr.get("level") in ("golden", "possible") \
            and not storm.get("veto"):
        out.append(mr["headline"])
    cd = t.get("compass_declination") or {}
    if cd.get("level") == "notable" and not storm.get("veto"):
        out.append(cd["headline"])
    hz = t.get("horizon") or {}
    if hz.get("level") == "coach" and t["score"] >= 40 \
            and not storm.get("veto"):
        out.append("🏙️ " + hz["headline"] + " Check your skyline "
                   "with the horizon slider in tonight's plan.")
    dr = t.get("cloud_drift") or {}
    if dr.get("level") == "fast" and t["score"] >= 40 \
            and not storm.get("veto"):
        out.append("🌀 " + dr["headline"])
    dw = t.get("lens_dew") or {}
    if dw.get("level") == "high" and t["score"] >= 40 \
            and not storm.get("veto"):
        out.append(dw["headline"] + " Microfibre cloth in a dry "
                   "pocket.")
    sm = t.get("smoke_haze") or {}
    if (sm.get("level") in ("smoky", "thick")
            or (sm.get("level") == "hazy" and t["score"] >= 75)) \
            and not storm.get("veto"):
        out.append(sm["headline"])
    mw = t.get("mirror") or {}
    if mw.get("level") == "promising" and not storm.get("veto"):
        out.append(mw["headline"])
    fs = t.get("first_stars") or {}
    if fs.get("level") == "promising" and not storm.get("veto"):
        out.append(fs["headline"])
    rw = t.get("ride_wind")
    if rw and (rw["leave_buffer_minutes"] or (rw["gusts_kmh"] or 0) >= 40):
        out.append("🚲 " + rw["summary"])
    elif t["wind_kmh"] >= 25:
        out.append(f"Windy ({t['wind_kmh']} km/h) — allow extra time cycling back.")
    return out

def photo_tips(t):
    """Tonight's shot list, tailored to the forecast — not generic tips."""
    tips = []
    if (t.get("storm") or {}).get("veto"):
        tips.append("⛈️ Shoot the storm light from indoors only — no "
                    "rooftops, hilltops or lakesides while lightning is "
                    "in the window.")
    if t["score"] >= 60:
        tips.append(f"Arrive by {t['arrive_by']} and frame a foreground silhouette "
                    f"(shoreline, reeds, your bike) against the {t['compass_degrees']}° {t['compass']} sky.")
        tips.append("Tap the brightest part of the sky, lock focus/exposure, then "
                    "drag exposure down about −0.7 EV so the colours don't blow out.")
    elif t["score"] >= 40:
        tips.append("Keep the horizon low in frame — any glow will hug it — and "
                    "include a dark foreground shape for contrast.")
    else:
        tips.append("Flat light tonight: skip the wide sky shot and hunt for "
                    "reflections, silhouettes and moody close-ups instead.")
    if t["fire_cloud"] == "high":
        pg = t.get("peak_glow") or {}
        tips.append(f"Fire-cloud setup: don't leave at sunset ({t['sunset']}) — "
                    f"peak glow is predicted ≈ {pg.get('peak_time', '10–15 min later')} "
                    f"({pg.get('relative', 'after sunset')}). "
                    "Shoot a panorama or a short timelapse then.")
    if t["clouds"]["low"] >= 50:
        tips.append(f"Low cloud ({t['clouds']['low']}%) may hide the disc itself — "
                    "watch for light leaking under the cloud edge and be ready "
                    "for a brief, dramatic gap.")
    if t["rain_probability"] >= 20:
        tips.append(f"Rain chance {t['rain_probability']}%: wipe the lens often and "
                    "look for wet-ground reflections of the sky.")
    gr = t.get("ground") or {}
    if gr.get("reflection") in ("high", "medium"):
        mirror = next((a["text"] for a in gr.get("actions") or []
                       if a["icon"] == "🪞"), None)
        if mirror:
            tips.insert(1, "💧 " + mirror)
    me = t.get("meteor") or {}
    if me.get("level") == "promising":
        tips.insert(1, f"☄️ Meteor shot: tripod, widest lens, 15–25 s "
                       f"exposures back to back after true night — "
                       f"{me['shower']} at ≈ {me['estimated_per_hour']}/h "
                       f"rewards patience, not single frames.")
    sn = t.get("snow") or {}
    if sn.get("state") in ("falling", "cover") and not (t.get("storm") or {}).get("veto"):
        snow_shot = next((a["text"] for a in sn.get("actions") or []
                          if a["icon"] == "📷"), None)
        if snow_shot:
            tips.insert(1, "❄️ " + snow_shot)
    op = t.get("optical") or {}
    if op.get("level") == "promising" \
            and not (t.get("storm") or {}).get("veto"):
        _belt = next((p for p in op.get("phenomena") or []
                      if p["key"] == "belt_of_venus"), None)
        if _belt and _belt["chance_pct"] >= 35:
            tips.insert(1, f"🎀 Belt of Venus {_belt['window']}: turn "
                           f"your back on the sunset, face "
                           f"{_belt['look_degrees']}° "
                           f"{_belt['look_compass']} and shoot the pink "
                           f"band above Earth's blue-grey shadow — "
                           f"panorama, horizon low.")
        else:
            _best_p = next((p for p in op.get("phenomena") or []
                            if p["key"] == op.get("best")), {})
            tips.insert(1, f"{_best_p.get('icon', '🎀')} "
                           f"{op['best_name']} ≈{op['chance_pct']}% "
                           f"tonight — underexpose ~1 EV and block the "
                           f"disc with a building edge.")
    sd = t.get("sun_disc") or {}
    if sd.get("level") == "promising" \
            and not (t.get("storm") or {}).get("veto"):
        tips.insert(1, f"🟢 Green-flash watch: roll video from disc "
                       f"contact {sd['first_contact']} through the "
                       f"last sliver {sd['last_sliver']} — the green "
                       f"rim lasts 1–2 seconds; watch the screen, "
                       f"never stare at the disc.")
    pl = t.get("planets") or {}
    if pl.get("level") == "promising" \
            and not (t.get("storm") or {}).get("veto"):
        _bp = next((x for x in pl.get("planets") or []
                    if x["name"] == pl.get("best")), {})
        tips.insert(1, f"🪐 Planet shot: {_bp.get('name', 'the planet')} "
                       f"≈{_bp.get('altitude_deg', '?')}° up facing "
                       f"{_bp.get('azimuth_deg', '?')}° "
                       f"{_bp.get('compass', '')} at blue-hour end — "
                       "tripod, widest aperture, ISO 800, 2–5 s with a "
                       "dark foreground silhouette; longer trails the "
                       "stars.")
    dk = t.get("dark_sky") or {}
    if dk.get("level") == "promising" \
            and not (t.get("storm") or {}).get("veto"):
        _mw = dk.get("milky_way") or {}
        tips.insert(1, f"🔭 Dark-sky shot: tripod, widest aperture, "
                       f"ISO 1600–3200, 10–20 s"
                       + (f" facing {_mw.get('max_azimuth_deg', '?')}° "
                          f"{_mw.get('max_compass', '')} around "
                          f"{_mw.get('max_time', '')} for the Milky "
                          "Way core" if _mw.get("status") != "absent"
                          else " for the star fields")
                       + " — longer trails the stars; focus on a "
                       "bright star at 10x zoom first.")
    mr = t.get("moonrise") or {}
    if mr.get("level") in ("golden", "possible") \
            and not (t.get("storm") or {}).get("veto"):
        tips.insert(1, f"🌕 Moonrise shot {mr['moonrise']}: turn your "
                       f"back to the afterglow and shoot "
                       f"{mr['moonrise_degrees']}° {mr['moonrise_compass']} "
                       f"on your longest lens — the first 15 minutes "
                       f"look largest; expose for the moon's surface.")
    hz = t.get("horizon") or {}
    if hz.get("level") == "coach" and t["score"] >= 60 \
            and not (t.get("storm") or {}).get("veto"):
        _three = hz.get("three_deg") or {}
        tips.insert(1, f"🏙️ Skyline shot: a 3° roofline hides the "
                       f"disc at {_three.get('disc_hidden')} tonight, "
                       f"before the printed sunset — frame the disc "
                       f"meeting the skyline, then stay for the colour "
                       f"above it.")
    dr = t.get("cloud_drift") or {}
    if dr.get("level") in ("fast", "notable") and t["score"] >= 60 \
            and not (t.get("storm") or {}).get("veto"):
        tips.insert(1, f"🌀 Cloud-traffic timelapse: the canvas "
                       f"drifts at "
                       f"{dr['canvas']['speed_kmh']} km/h toward "
                       f"{dr['canvas']['move_degrees']}° "
                       f"{dr['canvas']['move_compass']} — "
                       f"{dr['timelapse_interval']} intervals, "
                       f"start before peak glow and let the sky "
                       f"do the moving.")
    dw = t.get("lens_dew") or {}
    if dw.get("level") in ("high", "medium") and t["score"] >= 60 \
            and not (t.get("storm") or {}).get("veto"):
        tips.insert(1, f"💧 Lens-dew watch: spread closes to "
                       f"{dw['min_spread_c']}°C around "
                       f"{dw['worst_time']} — cap on between shots, "
                       f"wipe with microfibre before peak glow, and "
                       f"check the front element, not just the sky.")
    sm = t.get("smoke_haze") or {}
    if sm.get("level") in ("hazy", "smoky", "thick") \
            and t["score"] >= 40 \
            and not (t.get("storm") or {}).get("veto"):
        tips.insert(1, f"🟠 Haze shot: aerosol depth {sm['aod']} "
                       f"({sm['source_hint']}) — lock white balance "
                       f"near daylight so auto-WB does not erase the "
                       f"red, shoot earlier than usual before the "
                       f"disc fades into the murk, and expose for "
                       f"silhouettes against the glow.")
    mw = t.get("mirror") or {}
    if mw.get("level") in ("promising", "possible") \
            and t["score"] >= 60 \
            and not (t.get("storm") or {}).get("veto"):
        tips.insert(1, f"🪞 Mirror shot: surface should sit "
                       f"{mw['surface']} (calmest "
                       f"~{mw['calmest_time']}) — get low at the "
                       "water's edge, horizon centred, and fire in "
                       "the lulls between gusts.")
    fs = t.get("first_stars") or {}
    if fs.get("level") in ("promising", "possible") \
            and t["score"] >= 40 \
            and not (t.get("storm") or {}).get("veto") and fs.get("stars"):
        _fs = fs["stars"][0]
        tips.insert(1, f"⭐ First-star frame: {_fs['name']} ~"
                       f"{_fs['appears_at']} facing "
                       f"{_fs['azimuth_deg']}° {_fs['compass']} — "
                       f"2–4 s on a wall or tripod while the last "
                       f"colour band still holds.")
    rb = t.get("rainbow") or {}
    if rb.get("chance_pct", 0) >= 25:
        tips.insert(1, f"🌈 Rainbow watch {rb['check_window']}: turn your "
                       f"back to the sunset and shoot {rb['look_degrees']}° "
                       f"{rb['look_compass']} on wide angle — the arc spans "
                       f"about 42° around the antisolar point.")
    if t["wind_kmh"] >= 25:
        tips.append(f"Wind {t['wind_kmh']} km/h will shake a timelapse — brace the "
                    "phone on a bag or railing and use burst mode for stills.")
    if t["us_aqi"] is not None and t["us_aqi"] > 100:
        tips.append("Hazy air softens distant layers — lean into it with stacked "
                    "silhouettes rather than zooming into the murk.")
    if t["score"] >= 60 and t["fire_cloud"] != "high":
        tips.append("Bracket a few frames as the light changes; the sky can turn "
                    "in under a minute near sunset.")
    return tips[:4]

def kit_list(t):
    """Tonight's packing list, derived from the same forecast: what to
    bring so the ride out — and the dark ride home — goes smoothly.
    Empty on a stay-home evening: the window version needs no kit."""
    if t["score"] < 40:
        return []
    kit = []
    def add(icon, item, why, essential=False):
        kit.append({"icon": icon, "item": item, "why": why,
                    "essential": essential})
    add("🔦", "Bike lights, charged",
        f"you ride home after the {t['sunset']} sunset, in the dark", True)
    feels = t["feels_like_c"]
    if feels is not None and feels < 5:
        add("🧥", "Insulated jacket + gloves",
            f"feels like {feels}°C at sunset, colder standing still", True)
    elif feels is not None and feels < 12:
        add("🧥", "Warm layer",
            f"feels like {feels}°C, and you'll be standing still", True)
    elif feels is not None and feels < 20:
        add("👕", "Light extra layer",
            f"feels like {feels}°C once the sun drops")
    if feels is not None and feels >= 24:
        add("💧", "Water bottle", f"feels like {feels}°C on the ride out", True)
    elif t["spot"]["ride_minutes"] >= 30:
        add("💧", "Water bottle",
            f"{t['spot']['ride_minutes']} min each way")
    if t["rain_probability"] >= 40:
        add("☔", "Waterproof shell",
            f"rain chance {t['rain_probability']}% around sunset", True)
    elif t["rain_probability"] >= 20:
        add("☂️", "Compact umbrella",
            f"rain chance {t['rain_probability']}% — just in case")
    if t["wind_kmh"] >= 25:
        add("🌬️", "Windbreaker, nothing loose",
            f"wind {t['wind_kmh']} km/h will flap and chill", True)
    if t["us_aqi"] is not None and t["us_aqi"] > 150:
        add("😷", "Mask", f"US AQI {t['us_aqi']} ({t['aqi_label']})", True)
    elif t["us_aqi"] is not None and t["us_aqi"] > 100:
        add("😷", "Mask if you're sensitive",
            f"US AQI {t['us_aqi']} ({t['aqi_label']})")
    if t["visibility_km"] < 5:
        add("🦺", "Reflective vest",
            f"visibility only {t['visibility_km']} km for the ride home", True)
    ff = t.get("fog_frost") or {}
    if ff.get("fog_level") in ("high", "medium") and t["visibility_km"] >= 5:
        add("🦺", "Reflective vest",
            "fog may form on the ride home even if sunset is clear", True)
    if ff.get("frost_level") in ("high", "medium"):
        add("🧤", "Warm gloves",
            "frost risk after dark — cold hands brake late", True)
    dw = t.get("lens_dew") or {}
    if dw.get("level") == "high":
        add("🧽", "Microfibre cloth, dry pocket",
            "lens dew likely — the front element will mist between "
            "shots", True)
    sm = t.get("smoke_haze") or {}
    if sm.get("level") in ("smoky", "thick"):
        add("😷", "Well-fitting mask (FFP2/N95)",
            "smoke/dust haze at sunset — you breathe far more air "
            "cycling than standing at the spot", True)
    gl = t.get("glare") or {}
    if gl.get("level") in ("high", "medium"):
        add("🕶️", "Sunglasses + clear lenses",
            f"{gl['level']} low-sun glare on the ride out; swap to clear "
            "for the dark ride home", gl["level"] == "high")
    me = t.get("meteor") or {}
    if me.get("level") == "promising":
        add("🔴", "Blanket + red torch",
            f"{me['shower']} after true night — warm and dark-adapted "
            f"beats bright and cold")
    sn = t.get("snow") or {}
    if sn.get("state") in ("falling", "cover", "refreeze"):
        add("🥾", "Waterproof boots + spare gloves",
            "snow underfoot and a cold ride home; wet gloves "
            "brake late", sn.get("level") == "high")
    ba = t.get("barometer") or {}
    if ba.get("trend") == "falling_fast" and t["rain_probability"] < 20:
        add("🧥", "Waterproof shell",
            "barometer falling fast — a front is coming and the "
            "forecast can deteriorate before the ride home")
    uv = t.get("uv") or {}
    if uv.get("level") in ("high", "moderate"):
        add("🧴", "Sunscreen + cap",
            f"UV {uv.get('leave_uv')} at leave-by — protection "
            f"until {uv.get('safe_from') or 'sunset'}",
            uv.get("level") == "high")
    gr = t.get("ground") or {}
    if gr.get("state") == "puddles":
        add("🧦", "Spare socks",
            "puddles likely — one splash and the ride home is miserable")
    if t["score"] >= 75:
        add("📷", "Mini tripod",
            "a strong sky deserves a steady timelapse")
    if t["rain_probability"] >= 20:
        add("🧽", "Lens cloth", "drops on the lens ruin the shot")
    th = t.get("thermal") or {}
    if th.get("kind") == "heat" and th.get("level") in ("high", "moderate"):
        add("🧂", f"Electrolytes + ≈{th.get('water_ml')} ml water",
            f"shade-WBGT {th.get('wbgt_shade_c')}°C on the ride out; "
            "salt as well as water for the whole trip",
            th.get("level") == "high")
    if th.get("kind") == "cold" and th.get("level") in ("high", "moderate"):
        add("🧣", "Mittens + neck/ear cover",
            f"wind chill {th.get('wind_chill_c')}°C on the moving bike "
            "coming home", th.get("level") == "high")
    kit.sort(key=lambda k: not k["essential"])
    return kit[:6]

def time_budget_options(score, chosen_spot, sunset_dt, best_start, best_end, az):
    """Plan around the evening you actually have, not the ideal one.

    For each total time budget (door to door) the agent re-plans: the
    full trip if it fits, a nearer spot or a shorter viewing window
    centred on sunset if it does not, and an honest window glance when
    no ride fits at all. A poor sky stays a window glance at every
    budget — more time does not fix a flat sunset."""
    compass = COMPASS8[round(az / 45) % 8]
    options = []
    for budget in (20, 40, 60, 90):
        window = None
        if score >= 40:
            feasible = []
            for spot in SPOTS:
                viewing = budget - 2 * spot[2]
                if viewing >= 15:
                    feasible.append((spot, min(viewing, 35)))
            pick = None
            for spot, viewing in feasible:
                if spot == chosen_spot and viewing >= 20:
                    pick = (spot, viewing)
                    break
            if pick is None and feasible:
                # Adapt by horizon quality first (lakeside > wetland >
                # riverside) once a spot still leaves 25+ min of sky;
                # otherwise take whichever feasible spot buys most time.
                quality = [SPOTS[0], SPOTS[2], SPOTS[1], SPOTS[3]]
                pick = next((x for spot in quality for x in feasible
                             if x[0] == spot and x[1] >= 25), None)
                if pick is None:
                    pick = max(feasible, key=lambda x: (x[1], -x[0][2]))
            if pick is not None:
                spot, viewing = pick
                if viewing >= 35:
                    view_start, view_end = best_start, best_end
                    viewing = round((best_end - best_start).total_seconds() / 60)
                else:
                    view_start = sunset_dt - timedelta(minutes=round(viewing * 0.4))
                    view_end = view_start + timedelta(minutes=viewing)
                leave = view_start - timedelta(minutes=spot[2])
                back = view_end + timedelta(minutes=spot[2])
                mode = ("full" if viewing >= 35 and spot == chosen_spot else
                        "adapted" if spot != chosen_spot else "short")
                if mode == "full":
                    headline = (f"The full plan fits: {spot[0]}, the whole "
                                f"best window, back by {back:%H:%M}.")
                elif mode == "adapted":
                    headline = (f"{chosen_spot[0]} does not fit in {budget} min, "
                                f"so I moved you to {spot[0]} — {viewing} min of "
                                f"sky beats a rushed ride.")
                else:
                    headline = (f"A short, sharp trip: {spot[0]} for the "
                                f"{viewing} minutes around sunset itself.")
                window = {"budget_minutes": budget, "mode": mode,
                          "spot": spot[0], "ride_minutes": spot[2],
                          "viewing_minutes": viewing,
                          "leave_by": f"{leave:%H:%M}",
                          "viewing_window": f"{view_start:%H:%M}–{view_end:%H:%M}",
                          "back_by": f"{back:%H:%M}",
                          "total_minutes": 2 * spot[2] + viewing,
                          "headline": headline}
        if window is None:
            viewing = min(budget, 15)
            view_start = sunset_dt - timedelta(minutes=round(viewing / 3))
            view_end = view_start + timedelta(minutes=viewing)
            why = ("tonight is not worth a ride at any budget" if score < 40
                   else f"no ride fits inside {budget} minutes")
            window = {"budget_minutes": budget, "mode": "window",
                      "spot": "Window / doorstep", "ride_minutes": 0,
                      "viewing_minutes": viewing,
                      "leave_by": f"{view_start:%H:%M}",
                      "viewing_window": f"{view_start:%H:%M}–{view_end:%H:%M}",
                      "back_by": f"{view_end:%H:%M}",
                      "total_minutes": viewing,
                      "headline": (f"Window version — {why}. Face {az}° {compass} "
                                   f"for the {viewing} minutes around sunset.")}
        options.append(window)
    recommended = next((o["budget_minutes"] for o in options
                        if o["mode"] in ("full", "short")), 60)
    return {"options": options, "recommended_budget": recommended,
            "note": ("Door-to-door budgets: ride out + viewing + ride home. "
                     "Shorter budgets move the spot nearer or trim the "
                     "window to the minutes around sunset itself.")}


PART_MAX = {"mid_high_cloud": 35, "low_cloud": 25, "clear_west": 20,
            "visibility": 15, "trend": 5}
PART_WHY = {
    "mid_high_cloud": "not enough mid/high cloud to catch the colour",
    "low_cloud": "low cloud sitting in front of the sun",
    "clear_west": "rain risk toward the sunset",
    "visibility": "haze dulling the light",
    "trend": "cloud building rather than clearing into sunset",
}

def agent_call(days):
    """The agent's one-line decision for today, with its reasoning — and,
    on a poor day, the better day this week it would save the trip for."""
    t = days[0]
    upcoming = _upcoming_days(days)
    best = max(upcoming, key=lambda d: d["score"])
    weak = max(PART_MAX, key=lambda k: PART_MAX[k] - t["score_parts"][k])
    if t["score"] >= 80:
        decision, headline = "GO", "Drop what you're doing — this is the evening."
    elif t["score"] >= 60:
        decision, headline = "GO", "Worth heading out for this one."
    elif t["score"] >= 40:
        decision, headline = "MAYBE", "Only if you're already out and about."
    else:
        decision, headline = "SKIP", "Save the ride — tonight won't deliver."
    reasons = []
    storm = t.get("storm") or {}
    if storm.get("veto"):
        decision = "SKIP"
        headline = "⛈️ Stay in — thunderstorm safety veto tonight."
        before = storm.get("sky_score_before_cap")
        reasons.append(f"thunderstorm forecast {storm.get('storm_times', '')} "
                       "around sunset; lightning outranks colour"
                       + (f" (the sky alone would score {before}/100)"
                          if before is not None else ""))
    elif storm.get("level") == "watch":
        reasons.append("thunderstorm nearby outside the sunset window — "
                       "the re-check decides")
    if t["fire_cloud"] == "high":
        reasons.append("fire-cloud setup looks strong")
    if t["score"] < 80:
        why = PART_WHY[weak]
        if weak == "mid_high_cloud":
            # The canvas scores best at 25-65% cover; a near-solid sheet
            # loses points the other way, so say which side tonight is on.
            mh = max(t["clouds"]["mid"], t["clouds"]["high"])
            if mh > 65:
                why = (f"too much high cloud ({mh}% cover) — a near-solid "
                       "sheet mutes the colour instead of catching it")
        reasons.append("main drag: " + why)
    if t["us_aqi"] is not None and t["us_aqi"] > 100:
        reasons.append(f"air quality is {t['aqi_label']} (US AQI {t['us_aqi']})")
    detail = "; ".join(reasons).capitalize() + "." if reasons else ""
    better = None
    if best["date"] != t["date"] and best["score"] >= t["score"] + 15:
        better = {"date": best["date"], "score": best["score"],
                  "sunset": best["sunset"], "leave_by": best["leave_by"]}
        # Not appended to detail: the call card already shows this day
        # once — as the week's-best chip (GO/MAYBE) or the Better bet /
        # Leave then facts (SKIP) — so repeating it in the reasoning
        # line put the same date and score twice in the first screen.
    # After tonight's window ends the dashboard and /briefing.txt roll
    # to tomorrow; the JSON call must not leave an agent consumer acting
    # on a stale decision for an evening already gone. Tonight's call
    # stays as-is (backwards compatible) and next_call carries
    # tomorrow's, so a consumer can switch without re-deriving it.
    try:
        passed = datetime.now(timezone.utc) > datetime.fromisoformat(
            t["best_end_iso"])
    except (KeyError, TypeError, ValueError):
        passed = False
    next_call = None
    if passed and len(days) > 1:
        n = days[1]
        n_decision = ("GO" if n["score"] >= 60 else
                      "MAYBE" if n["score"] >= 40 else "SKIP")
        if (n.get("storm") or {}).get("veto"):
            n_decision = "SKIP"
        next_call = {"date": n["date"], "decision": n_decision,
                     "score": n["score"], "sunset": n["sunset"],
                     "leave_by": n["leave_by"],
                     "best_window": n["best_window"],
                     "compass_degrees": n["compass_degrees"],
                     "compass": n["compass"]}
    return {"decision": decision, "headline": headline, "detail": detail.strip(),
            "limiting_factor": weak, "better_day": better,
            "for_date": t["date"], "window_passed": passed,
            "next_call": next_call}

def human_day(iso):
    """'2027-01-04' -> 'Mon 4 Jan' — dates a judge reads at a glance,
    not ISO fragments like 01-04."""
    try:
        d = date.fromisoformat(iso)
    except (TypeError, ValueError):
        return str(iso)[5:]
    return d.strftime("%a ") + str(d.day) + d.strftime(" %b")

def agent_memory(today):
    """Read the agent's own journal back: how today compares with the last
    evening it logged, and the best evening it remembers. Home location
    only — a visitor's place is never compared with the home journal."""
    rows = [r for r in history(60)
            if isinstance(r.get("date"), str) and isinstance(r.get("score"), (int, float))
            and r["date"] < today["date"]]
    if not rows:
        return {"entries": 0, "previous": None, "best": None, "go_evenings": 0,
                "summary": "No earlier evenings in my journal yet — today will be the first I remember."}
    prev = max(rows, key=lambda r: r["date"])
    best = max(rows, key=lambda r: r["score"])
    delta = today["score"] - round(prev["score"])
    if delta:
        trend = (f"{abs(delta)} point{'s' if abs(delta) != 1 else ''} "
                 f"{'above' if delta > 0 else 'below'} {human_day(prev['date'])} "
                 f"({round(prev['score'])}/100)")
    else:
        trend = f"level with {human_day(prev['date'])} ({round(prev['score'])}/100)"
    go = sum(1 for r in rows if r["score"] >= 60)
    summary = (f"Today is {trend}. Best evening I remember: {human_day(best['date'])} "
               f"at {round(best['score'])}/100 · {go} GO evening{'s' if go != 1 else ''} "
               f"in the {len(rows)} evening{'s' if len(rows) != 1 else ''} before today.")
    return {"entries": len(rows),
            "previous": {"date": prev["date"], "score": round(prev["score"]), "delta": delta},
            "best": {"date": best["date"], "score": round(best["score"])},
            "go_evenings": go, "summary": summary}

def forecast_evolution(today, now=None):
    """How today's forecast has moved since the agent first logged it.

    A single score hides whether the sky is improving or falling apart.
    This reads every journal checkpoint for today (the 12:30 self-run,
    the pre-sunset re-check, any manual save), adds the current score,
    and says plainly whether the trend is improving, fading, steady or
    volatile — including whether the GO/MAYBE/SKIP call has flipped.
    Home location only: a visitor's sky has no journal to compare with."""
    now = now or datetime.now(TZ)
    labels = {"daily-agent": "12:30 journal",
              "pre-sunset-recheck": "pre-sunset re-check",
              "manual": "manual check"}
    rows = []
    for r in _journal_rows():
        if r.get("date") != today["date"] or not isinstance(
                r.get("score"), (int, float)):
            continue
        saved_at = r.get("saved_at") if isinstance(r.get("saved_at"), str) else ""
        try:
            when = datetime.fromisoformat(saved_at)
            clock = f"{when:%H:%M}"
        except ValueError:
            when, clock = None, "earlier"
        rows.append({"time": clock, "score": round(r["score"]),
                     "decision": _decision(round(r["score"])),
                     "source": labels.get(r.get("saved_by"), "journal"),
                     "_when": when})
    rows.sort(key=lambda r: (r["_when"] is None, r["_when"] or now))
    # Collapse consecutive repeats of the same score: the story is the
    # movement, not how often someone pressed save.
    points = []
    for r in rows:
        if points and points[-1]["score"] == r["score"]:
            continue
        points.append({k: r[k] for k in ("time", "score", "decision", "source")})
    current = {"time": "now", "score": today["score"],
               "decision": _decision(today["score"]), "source": "current forecast"}
    last_when = rows[-1]["_when"] if rows else None
    just_saved = (last_when is not None and rows[-1]["score"] == today["score"]
                  and abs((now - last_when).total_seconds()) < 120)
    if not just_saved:
        points.append(current)
    first, latest = points[0], points[-1]
    delta = latest["score"] - first["score"]
    spread = max(p["score"] for p in points) - min(p["score"] for p in points)
    flips = sum(1 for a, b in zip(points, points[1:])
                if a["decision"] != b["decision"])
    if not rows:
        trend = "first look"
        summary = (f"First look at today's sky: {today['score']}/100 "
                   f"({current['decision']}). I'll track how this moves "
                   "against my 12:30 journal and pre-sunset re-check.")
    else:
        if spread >= 15 and abs(delta) < 5:
            trend = "volatile"
            lead = "Volatile forecast"
        elif delta >= 5:
            trend = "improving"
            lead = "Forecast is improving"
        elif delta <= -5:
            trend = "fading"
            lead = "Forecast is fading"
        else:
            trend = "steady"
            lead = "Holding steady"
        path = " → ".join(str(p["score"]) for p in points)
        move = ("no change" if not delta else
                f"{'up' if delta > 0 else 'down'} {abs(delta)} "
                f"point{'s' if abs(delta) != 1 else ''}")
        summary = (f"{lead}: {path}/100 from {first['time']} to now "
                   f"({move}).")
        if first["decision"] != latest["decision"]:
            summary += (f" My call flipped {first['decision']} → "
                        f"{latest['decision']}.")
        elif flips:
            summary += (f" The call wobbled but is back to "
                        f"{latest['decision']}.")
        else:
            summary += f" Call remains {latest['decision']}."
    return {"entries": len(rows), "checkpoints": points, "trend": trend,
            "delta": delta, "spread": spread, "decision_flips": flips,
            "summary": summary}

def self_audit(today_score=None):
    """The agent grades its own homework: for every past day that has both
    a 12:30 journal score and a pre-sunset re-check score, how far did the
    noon call move, and did the GO/MAYBE/SKIP decision survive? This is
    the honest error bar on today's score, learned from the agent's own
    journal — no extra API call, home location only. With fewer than
    five paired days it refuses to call an optimistic/pessimistic lean:
    one or two evenings are an anecdote, not a tendency."""
    noon, recheck = {}, {}
    for r in _journal_rows():
        if not isinstance(r.get("date"), str) or not isinstance(
                r.get("score"), (int, float)):
            continue
        if r.get("saved_by") == "daily-agent":
            noon.setdefault(r["date"], round(r["score"]))
        elif r.get("saved_by") == "pre-sunset-recheck":
            recheck[r["date"]] = round(r["score"])  # last re-check wins
    pairs = [(d, noon[d], recheck[d]) for d in sorted(noon) if d in recheck]
    if not pairs:
        return {"pairs": 0, "mean_move": None, "max_move": None,
                "bias": None, "call_held": 0,
                "summary": ("No noon \u2192 re-check pairs in my journal yet, "
                            "so I can't grade my own noon calls \u2014 the "
                            "first pair lands after today's re-check.")}
    moves = [abs(b - a) for _, a, b in pairs]
    bias = round(sum(b - a for _, a, b in pairs) / len(pairs))
    held = sum(1 for _, a, b in pairs if _decision(a) == _decision(b))
    mean_move = round(sum(moves) / len(moves))
    if len(pairs) < 5:
        lean = "too few paired days to call a lean yet"
    else:
        lean = ("my noon score tends to run optimistic" if bias <= -3 else
                "my noon score tends to run pessimistic" if bias >= 3 else
                "no consistent optimistic/pessimistic lean")
    summary = (f"Across {len(pairs)} day{'s' if len(pairs) != 1 else ''} "
               f"with both checkpoints, my 12:30 score moved \u00b1{mean_move} "
               f"points by the pre-sunset re-check (worst \u00b1{max(moves)}), "
               f"and the GO/MAYBE/SKIP call held {held} of {len(pairs)} "
               f"time{'s' if len(pairs) != 1 else ''} \u2014 {lean}.")
    if today_score is not None and mean_move >= 2:
        lo = max(0, today_score - mean_move)
        hi = min(100, today_score + mean_move)
        cross = (" \u2014 across the GO line" if lo < 60 <= hi else
                 " \u2014 across the MAYBE line" if lo < 40 <= hi else "")
        summary += (f" So today's {today_score} could plausibly read "
                    f"{lo}\u2013{hi} by the re-check{cross}.")
    return {"pairs": len(pairs), "mean_move": mean_move,
            "max_move": max(moves), "bias": bias, "call_held": held,
            "summary": summary}

def dawn_patrol(days):
    """Tonight vs tomorrow morning, one agent decision: chase the sunset,
    set an alarm for sunrise, do both, or sleep through both. Tomorrow's
    sunrise is scored with the same formula as tonight's sunset, so the
    comparison is like-for-like — no extra API call, the hourly data for
    tomorrow morning is already in the 7-day forecast. Once tonight's
    window has closed the decision left is tomorrow's: set an alarm for
    dawn or wait for tomorrow evening — so the pairing rolls to those
    two skies instead of arguing with a sunset already gone, matching
    the call card, briefing and share card."""
    tonight = days[0]
    dawn = days[1]["dawn"] if len(days) > 1 else tonight["dawn"]
    if len(days) > 1 and _upcoming_days(days)[0] is not tonight:
        evening, ts, ds = days[1], days[1]["score"], dawn["score"]
        if ts >= 60 and ds >= 60:
            verdict = "BOTH"
            headline = "A double-header tomorrow: sunrise and sunset both deliver."
            detail = (f"Sunrise {dawn['sunrise']} scores {ds}/100 (alarm "
                      f"{dawn['alarm']}); sunset {evening['sunset']} scores "
                      f"{ts}/100. Both earn the trip.")
        elif ds >= 60 and ds > ts:
            verdict = "ALARM"
            headline = "Set the alarm — tomorrow's sunrise beats tomorrow evening."
            detail = (f"Sunrise {dawn['sunrise']} scores {ds}/100 against "
                      f"evening's {ts}/100. Alarm {dawn['alarm']}, leave by "
                      f"{dawn['leave_by']}, face {dawn['compass_degrees']}° "
                      f"{dawn['compass']}.")
        elif ts >= 60:
            verdict = "EVENING"
            headline = "Sleep in — tomorrow evening is the one, dawn won't match it."
            detail = (f"Tomorrow's sunset {evening['sunset']} scores {ts}/100 "
                      f"against dawn's {ds}/100 at {dawn['sunrise']}; "
                      "no alarm needed.")
        elif ds >= 40 and ds > ts:
            verdict = "MAYBE_DAWN"
            headline = ("Neither tomorrow sky is a sure thing, but dawn "
                        "edges it if you're up anyway.")
            detail = (f"Sunrise {dawn['sunrise']} {ds}/100, evening "
                      f"{evening['sunset']} {ts}/100 — only worth the "
                      f"{dawn['alarm']} alarm if you're an early riser.")
        else:
            verdict = "NEITHER"
            headline = "Neither tomorrow dawn nor tomorrow evening earns the trip."
            detail = (f"Sunrise {dawn['sunrise']} {ds}/100, sunset "
                      f"{evening['sunset']} {ts}/100 — the agent will keep "
                      "watching for a better sky.")
        return {"verdict": verdict, "headline": headline, "detail": detail,
                "tonight_score": ts, "tonight_sunset": evening["sunset"],
                "evening_date": evening["date"], "rolled": True,
                "evening_label": "🌇 Tomorrow eve",
                "dawn_label": "🌅 Tomorrow",
                "subtitle": ("— tomorrow's sunset vs tomorrow's sunrise, "
                             "same formula"),
                "tomorrow": dawn}
    ts, ds = tonight["score"], dawn["score"]
    if ts >= 60 and ds >= 60:
        verdict = "BOTH"
        headline = "A double-header: tonight's sunset and tomorrow's sunrise both deliver."
        detail = (f"Sunset {tonight['sunset']} scores {ts}/100; sunrise {dawn['sunrise']} "
                  f"scores {ds}/100. Alarm for {dawn['alarm']} if you want both.")
    elif ds >= 60 and ds > ts:
        verdict = "ALARM"
        headline = "Skip tonight — tomorrow's sunrise is the better sky. Set the alarm."
        detail = (f"Tonight only {ts}/100, but sunrise {dawn['sunrise']} scores {ds}/100. "
                  f"Alarm {dawn['alarm']}, leave by {dawn['leave_by']}, "
                  f"face {dawn['compass_degrees']}° {dawn['compass']}.")
    elif ts >= 60:
        verdict = "TONIGHT"
        headline = "Tonight is the one — tomorrow's sunrise won't match it. Sleep in."
        detail = (f"Sunset scores {ts}/100 against tomorrow's {ds}/100 at "
                  f"{dawn['sunrise']}; no alarm needed.")
    elif ds >= 40 and ds > ts:
        verdict = "MAYBE_DAWN"
        headline = "Neither is a sure thing, but dawn edges it if you're up anyway."
        detail = (f"Tonight {ts}/100, tomorrow's sunrise {dawn['sunrise']} {ds}/100 — "
                  f"only worth the {dawn['alarm']} alarm if you're an early riser.")
    else:
        verdict = "NEITHER"
        headline = "Neither tonight nor tomorrow dawn earns the trip. Rest up."
        detail = (f"Sunset {ts}/100, sunrise {dawn['sunrise']} {ds}/100 — "
                  "the agent will keep watching for a better sky.")
    return {"verdict": verdict, "headline": headline, "detail": detail,
            "tonight_score": ts, "tonight_sunset": tonight["sunset"],
            "evening_date": tonight["date"], "rolled": False,
            "evening_label": "🌇 Tonight", "dawn_label": "🌅 Tomorrow",
            "subtitle": ("— tonight's sunset vs tomorrow's sunrise, "
                         "same formula"),
            "tomorrow": dawn}

def _upcoming_days(days, now=None):
    """Evenings whose best window has not ended yet.

    The call card, briefing, JSON call and share card already roll to
    tomorrow once tonight's window closes; the week-level picks must
    do the same, or the agent can name an evening already gone as its
    primary, its week's best, or a calendar GO that the feed itself
    (which drops past events) will never deliver. A day with no
    parseable window end counts as upcoming — never hide a sky on a
    data glitch — and if every evening has ended the full list is
    returned rather than an empty plan."""
    now = now or datetime.now(timezone.utc)
    upcoming = []
    for d in days:
        try:
            ended = now > datetime.fromisoformat(d["best_end_iso"])
        except (KeyError, TypeError, ValueError):
            ended = False
        if not ended:
            upcoming.append(d)
    return upcoming or list(days)

def _dawn_ahead(d, now=None):
    """True while a day's sunrise event is still deliverable: the
    calendar feed drops events whose end (sunrise + 17 min) has
    passed, so the advertised GO-sunrise count must drop them too —
    this morning's dawn included. Unparseable sunrise counts as
    ahead, same never-hide-a-sky rule as _upcoming_days."""
    now = now or datetime.now(timezone.utc)
    try:
        end = datetime.fromisoformat(d["sunrise_iso"]) + timedelta(minutes=17)
    except (KeyError, TypeError, ValueError):
        return True
    return end > now

def week_plan(days):
    """Plan the week, not just tonight: rank all 7 evenings by a
    risk-adjusted score (headline score minus half its ± uncertainty, so a
    steady 72 beats a volatile 78), then commit to a strategy — one big
    evening, a primary plus a backup, or a rest week when nothing earns
    the ride. The agent spends the user's evenings like a budget instead
    of chasing every MAYBE."""
    ranked = []
    for d in days:
        pm = (d.get("confidence") or {}).get("plus_minus", 10)
        dt = date.fromisoformat(d["date"])
        ranked.append({
            "date": d["date"], "weekday": dt.strftime("%a"),
            "is_weekend": dt.weekday() >= 5,
            "score": d["score"], "plus_minus": pm,
            "risk_adjusted": d["score"] - round(pm / 2),
            "decision": _decision(d["score"]),
            "sunset": d["sunset"], "leave_by": d["leave_by"],
            "spot": d["spot"]["name"], "ride_minutes": d["spot"]["ride_minutes"],
            "fire_cloud": d["fire_cloud"],
        })
    ranked.sort(key=lambda r: (-r["risk_adjusted"], r["date"]))
    for i, r in enumerate(ranked):
        r["rank"] = i + 1
    go = [r for r in ranked if r["score"] >= 60]
    primary = go[0] if go else None
    backup = go[1] if len(go) > 1 else None
    if primary and backup:
        strategy = "primary + backup"
        headline = (f"Two evenings earn the ride — make {primary['weekday']} "
                    f"{primary['date'][5:]} the main event, keep "
                    f"{backup['weekday']} {backup['date'][5:]} as the backup.")
    elif primary:
        strategy = "one big evening"
        headline = (f"One evening stands out: {primary['weekday']} "
                    f"{primary['date'][5:]}. Save your energy for that one.")
    elif ranked and ranked[0]["score"] >= 40:
        strategy = "watch, don't chase"
        headline = ("No evening earns a special trip this week — the best, "
                    f"{ranked[0]['weekday']} {ranked[0]['date'][5:]} at "
                    f"{ranked[0]['score']}/100, is a glance-from-the-window sky.")
    else:
        strategy = "rest week"
        headline = ("A rest week: no evening ahead clears even "
                    "passing-by level. The agent keeps watching.")
    picks = [r for r in (primary, backup) if r]
    effort = sum(2 * r["ride_minutes"] for r in picks)
    detail_bits = []
    if primary:
        detail_bits.append(
            f"Primary {primary['date'][5:]}: {primary['score']}/100 "
            f"(risk-adjusted {primary['risk_adjusted']}, ±{primary['plus_minus']}), "
            f"leave by {primary['leave_by']} for {primary['spot']}.")
    if backup:
        detail_bits.append(
            f"Backup {backup['date'][5:]}: {backup['score']}/100 "
            f"(risk-adjusted {backup['risk_adjusted']}), leave by "
            f"{backup['leave_by']} — only if the primary clouds over.")
    if picks:
        detail_bits.append(
            f"Total riding if you do {'both' if backup else 'it'}: "
            f"~{effort} min round trip; no need to chase the rest.")
    return {"strategy": strategy, "headline": headline,
            "detail": " ".join(detail_bits),
            "primary": primary, "backup": backup,
            "go_evenings": len(go), "ranked": ranked,
            "method": ("ranked by risk-adjusted score = score − half the "
                       "± uncertainty, so steady skies beat volatile ones")}

def assess(lat=LAT, lon=LON, tz_name=TZ_NAME, tz_offset=None, label="Demo location"):
    w, aqi, cached_at = fetch_all(lat, lon, tz_name)
    tz = tzinfo_for(tz_name, tz_offset)
    days = [score_day(w, aqi, di, lat, tz, lon) for di in range(len(w["daily"]["sunset"]))]
    today = days[0]
    for di, d in enumerate(days):
        d["advice"] = advice(d)
        d["photo_tips"] = photo_tips(d)
        d["kit"] = kit_list(d)
        d["briefing"] = briefing(d, di)
    upcoming = _upcoming_days(days)
    best = max(upcoming, key=lambda d: d["score"])
    # Complete today's Plan C with what only the week view knows:
    # tomorrow's dawn score and the week's best evening.
    if len(days) > 1 and today.get("contingency"):
        dawn_next = days[1].get("dawn") or {}
        branch_c = today["contingency"]["branches"][2]
        if dawn_next.get("score", 0) >= 60:
            branch_c["action"] = (
                f"Set the dawn alarm for {dawn_next['alarm']} — tomorrow's "
                f"sunrise scores {dawn_next['score']}/100, face "
                f"{dawn_next['compass_degrees']}° {dawn_next['compass']}, "
                f"leave by {dawn_next['leave_by']}.")
        elif best["date"] != today["date"] and best["score"] >= 60:
            branch_c["action"] = (
                f"Save the ride for {best['date'][5:]} — the week's best "
                f"evening at {best['score']}/100 (leave by "
                f"{best['leave_by']} for {best['spot']['name']}).")
        else:
            branch_c["action"] = (
                "No GO golden hour in the next 7 days either — rest, "
                "practise the phrase, and let the agent keep watching.")
    home = (lat, lon, tz_name) == (LAT, LON, TZ_NAME)
    return {"today": today, "week": days, "agent_call": agent_call(days),
            "week_plan": week_plan(upcoming),
            "dawn_patrol": dawn_patrol(days),
            "phrase_review": phrase_review(today["date"]),
            "memory": agent_memory(today) if home else None,
            "forecast_evolution": forecast_evolution(today) if home else None,
            "self_audit": self_audit(today["score"]) if home else None,
            "best_day": {"date": best["date"], "score": best["score"]},
            "calendar_feed": {
                "path": "/feed.ics", "threshold": 60,
                "go_sunsets": sum(1 for d in upcoming if d["score"] >= 60),
                "go_sunrises": sum(
                    1 for d in days
                    if (d.get("dawn") or {}).get("score", 0) >= 60
                    and _dawn_ahead(d)),
                "note": ("Subscribe once and only GO golden hours (score 60+) "
                         "appear in your calendar; the feed refreshes itself "
                         "as forecasts change.")},
            "location": {"label": label, "timezone": tz_name,
                         "mode": "home" if (lat, lon, tz_name) == (LAT, LON, TZ_NAME) else "visitor"},
            "generated_at": datetime.now(tz).isoformat(timespec="seconds"),
            "data_age_minutes": round((time.time() - cached_at) / 60) if cached_at else 0,
            "agent": "Golden Hour Coach on a Fly Sprite"}

# The first paint only needs tonight in full. Shipping all 7 days'
# deep-dive watches made /api/today ~440 KB (week alone ~400 KB) for a
# strip of seven scores; the week now travels as summaries carrying
# exactly what the strip, the after-hours tomorrow call and the
# countdown read, and a tapped day fetches its full detail via
# ?day=0..6. Server-side consumers (briefing, feed, share card,
# journal) keep using the full assess() result untouched.
_WEEK_BADGES = ("storm", "fog_frost", "ground", "meteor", "aurora",
                "iss", "snow", "barometer", "uv", "thermal", "optical",
                "sun_disc", "planets", "dark_sky", "moonrise",
                "cloud_drift", "lens_dew", "smoke_haze", "mirror",
                "first_stars")
_WEEK_BADGE_KEYS = ("level", "state", "trend", "kind", "veto")


def week_summary(d):
    out = {k: d.get(k) for k in (
        "date", "score", "score_parts", "verdict", "sunset", "leave_by",
        "best_window", "compass_degrees", "compass", "leave_iso",
        "best_start_iso", "best_end_iso", "sunset_iso")}
    pg = d.get("peak_glow") or {}
    out["peak_glow"] = {"offset_minutes": pg.get("offset_minutes"),
                        "peak_time": pg.get("peak_time")}
    # Name + ride only (never coordinates): the after-hours call card
    # shows tomorrow's provisional spot from the summary, so a judge
    # landing late sees where, not just when.
    sp = d.get("spot") or {}
    if sp.get("name"):
        out["spot"] = {"name": sp["name"],
                       "ride_minutes": sp.get("ride_minutes")}
    for name in _WEEK_BADGES:
        v = d.get(name)
        if isinstance(v, dict):
            out[name] = {k: v[k] for k in _WEEK_BADGE_KEYS if k in v}
    return out


def public_result(result):
    """assess() result as the wire sees it: today full, week summarised."""
    result = dict(result)
    result["week"] = [week_summary(d) for d in result["week"]]
    return result


def briefing_text(result, day=None):
    """Tonight's call as plain text: one screen, no JSON to parse.

    The dashboard is rich and /api/today is complete, but an agent (or a
    lock-screen widget, or a human with curl) usually wants the decision
    first: GO/MAYBE/SKIP, score, compass, leave-by, spot, phrase, and
    the week's best evening if tonight is not it. Built only from the
    assessment already computed — no extra upstream call — and it never
    echoes coordinates, only the place label the caller supplied.

    After tonight's best window ends it rolls to tomorrow's call, like
    the dashboard call card: a plain-text reader landing late must not
    be told to leave by a time already past for an evening already
    gone. Tonight's closing score stays in the header for honesty.

    An explicit day=0..6 names that forecast evening exactly — no
    rollover, even for day 0 after its window — so an agent planning
    tomorrow reads tomorrow's briefing, not tonight's by mistake."""
    t = result["today"]
    tonight = None
    week = result.get("week") or []
    if day is not None:
        if not 0 <= day < len(week):
            raise ValueError("day out of range")
        t = week[day]
    else:
        try:
            passed = datetime.now(timezone.utc) > datetime.fromisoformat(
                t["best_end_iso"])
        except (KeyError, TypeError, ValueError):
            passed = False
        if passed and len(week) > 1:
            tonight, t = t, week[1]
    b = t.get("briefing") or {}
    peak = (t.get("peak_glow") or {}).get("peak_time")
    header = (f"Golden Hour Coach — {t['date']} "
              f"({result['location']['label']})")
    if tonight is not None:
        header += (f" · tomorrow's call (tonight's window has passed, "
                   f"closed {tonight['score']}/100)")
    lines = [
        header,
        f"{b.get('decision', '')} · sunset {t['score']}/100 · {t['verdict']}",
        f"Sunset {t['sunset']} · face {t['compass_degrees']}° {t['compass']}"
        + (f" · peak glow {peak}" if peak else ""),
        f"Leave by {t['leave_by']} · {t['spot']['name']} "
        f"({t['spot']['ride_minutes']} min ride) · best {t['best_window']}",
        f"Phrase: {t['phrase']['en']} — {t['phrase']['zh']}",
    ]
    best = result.get("best_day") or {}
    if best.get("date") and best["date"] != t["date"]:
        lines.append(f"Best this week: {best['date']} at {best['score']}/100")
    if b.get("text"):
        # briefing() already names the evening it describes
        # (tonight / tomorrow evening / weekday), so the rolled
        # call needs no string surgery here.
        text = b["text"]
        lines += ["", text]
    full = "/api/today" if day is None else f"/api/today?day={day}"
    lines += ["", f"Full JSON: {full} · Guide: /llms.txt"]
    return "\n".join(lines) + "\n"

def _ics_escape(s):
    return (str(s).replace("\\", "\\\\").replace(";", "\\;")
            .replace(",", "\\,").replace("\r\n", "\\n").replace("\n", "\\n"))

def _ics_fold(line):
    """RFC 5545 folding: no physical line longer than 75 octets."""
    out, cur = [], ""
    for ch in line:
        if len((cur + ch).encode()) > 72:
            out.append(cur)
            cur = " " + ch
        else:
            cur += ch
    out.append(cur)
    return out

def calendar_feed(result):
    """A subscribable calendar of only the GO golden hours (score 60+).

    The one-tap .ics is a snapshot; this feed is the agent on retainer:
    subscribe once and sunsets — plus dawn-patrol sunrises — worth the
    trip appear in your calendar by themselves, refresh as forecasts
    change, and quietly vanish if a sky falls apart. MAYBE/SKIP days
    never clutter the calendar. Event UIDs are stable per date so a
    refreshed forecast updates the event instead of duplicating it.
    No coordinates appear in the feed, only the place label."""
    now = datetime.now(timezone.utc)
    stamp = now.strftime("%Y%m%dT%H%M%SZ")
    tag = hashlib.sha256(
        f"{result['location']['label']}|{result['location']['timezone']}"
        .encode()).hexdigest()[:8]
    events = []
    def add(uid, start, end, summary, where, desc):
        if end <= now:  # a feed is for what's ahead, not a diary
            return
        events.append((start, [
            "BEGIN:VEVENT", f"UID:{uid}-{tag}@golden-hour-coach",
            f"DTSTAMP:{stamp}",
            f"DTSTART:{start.astimezone(timezone.utc):%Y%m%dT%H%M%SZ}",
            f"DTEND:{end.astimezone(timezone.utc):%Y%m%dT%H%M%SZ}",
            f"SUMMARY:{_ics_escape(summary)}",
            f"LOCATION:{_ics_escape(where)}",
            f"DESCRIPTION:{_ics_escape(desc)}",
            "BEGIN:VALARM", "TRIGGER:-PT10M", "ACTION:DISPLAY",
            f"DESCRIPTION:{_ics_escape('Leave for golden hour')}",
            "END:VALARM", "END:VEVENT"]))
    for d in result["week"]:
        if d["score"] >= 60:
            desc = "\n".join(
                [f"Sunset score {d['score']}/100 — {d['verdict']}. "
                 f"Face {d['compass_degrees']}° {d['compass']}. "
                 f"Fire-cloud chance {d['fire_cloud']}."]
                + [f"{s['time']} {s['icon']} {s['text']}" for s in d["plan"]]
                + ([f"Pack: {', '.join(k['item'] for k in d['kit'])}"]
                   if d.get("kit") else [])
                + ([f"Glare: {d['glare']['headline']}"]
                   if (d.get("glare") or {}).get("level")
                   in ("high", "medium") else [])
                + ([f"Ground: {d['ground']['headline']}"]
                   if (d.get("ground") or {}).get("state")
                   in ("puddles", "wet") else [])
                + ([f"Snow: {d['snow']['headline']}"]
                   if (d.get("snow") or {}).get("level")
                   in ("high", "medium") else [])
                + ([f"Barometer: {d['barometer']['headline']}"]
                   if (d.get("barometer") or {}).get("level")
                   == "notable" else [])
                + ([f"UV: {d['uv']['headline']}"]
                   if (d.get("uv") or {}).get("level")
                   in ("high", "moderate") else [])
                + ([f"Thermal: {d['thermal']['headline']}"]
                   if (d.get("thermal") or {}).get("level")
                   in ("high", "moderate") else [])
                + ([f"Optical: {d['optical']['headline']}"]
                   if (d.get("optical") or {}).get("level")
                   in ("promising", "possible") else [])
                + ([f"Sun disc: {d['sun_disc']['headline']}"]
                   if (d.get("sun_disc") or {}).get("level")
                   in ("promising", "possible") else [])
                + ([f"Planets: {d['planets']['headline']}"]
                   if (d.get("planets") or {}).get("level")
                   in ("promising", "possible") else [])
                + ([f"Dark sky: {d['dark_sky']['headline']}"]
                   if (d.get("dark_sky") or {}).get("level")
                   in ("promising", "possible") else [])
                + ([f"Moonrise: {d['moonrise']['headline']}"]
                   if (d.get("moonrise") or {}).get("level")
                   in ("golden", "possible") else [])
                + ([f"Horizon: {d['horizon']['headline']}"]
                   if (d.get("horizon") or {}).get("level")
                   == "coach" else [])
                + ([f"Cloud traffic: {d['cloud_drift']['headline']}"]
                   if (d.get("cloud_drift") or {}).get("level")
                   == "fast" else [])
                + ([f"Lens dew: {d['lens_dew']['headline']}"]
                   if (d.get("lens_dew") or {}).get("level")
                   == "high" else [])
                + ([f"Smoke haze: {d['smoke_haze']['headline']}"]
                   if (d.get("smoke_haze") or {}).get("level")
                   in ("smoky", "thick") else [])
                + ([f"Mirror water: {d['mirror']['headline']}"]
                   if (d.get("mirror") or {}).get("level")
                   == "promising" else [])
                + ([f"First star: {d['first_stars']['headline']}"]
                   if (d.get("first_stars") or {}).get("level")
                   == "promising" else [])
                + [f"F1 phrase: “{d['phrase']['en']}”"])
            add(f"ghc-sunset-{d['date']}",
                datetime.fromisoformat(d["leave_iso"]),
                datetime.fromisoformat(d["best_end_iso"]),
                f"🌇 Golden hour {d['score']}/100 — {d['spot']['name']}",
                d["spot"]["name"], desc)
        dawn = d.get("dawn") or {}
        if dawn.get("score", 0) >= 60:
            sunrise = datetime.fromisoformat(d["sunrise_iso"])
            start = sunrise - timedelta(minutes=18 + d["spot"]["ride_minutes"] + 10)
            desc = (f"Sunrise score {dawn['score']}/100 (dawn patrol, same "
                    f"formula as sunset). Alarm {dawn['alarm']}, leave by "
                    f"{dawn['leave_by']}, face {dawn['compass_degrees']}° "
                    f"{dawn['compass']}. Best window {dawn['best_window']}.")
            add(f"ghc-sunrise-{d['date']}", start,
                sunrise + timedelta(minutes=17),
                f"🌅 Sunrise {dawn['score']}/100 — {d['spot']['name']}",
                d["spot"]["name"], desc)
    lines = ["BEGIN:VCALENDAR", "VERSION:2.0",
             "PRODID:-//Golden Hour Coach//GO feed//EN",
             "X-WR-CALNAME:Golden Hour Coach (GO only)",
             "X-WR-CALDESC:Only golden hours scoring 60+ — sunsets and "
             "dawn-patrol sunrises worth the trip. Refreshes itself.",
             "REFRESH-INTERVAL;VALUE=DURATION:PT6H",
             "X-PUBLISHED-TTL:PT6H"]
    for _, ev in sorted(events, key=lambda e: e[0]):
        lines.extend(ev)
    lines.append("END:VCALENDAR")
    return "\r\n".join(l for line in lines for l in _ics_fold(line)) + "\r\n"

# Static 1200x630 PNG link-preview card (the dusk identity, no score,
# so it never goes stale). Social crawlers reject SVG og:images and
# relative og:image URLs, so the page head points here with an
# absolute URL; the live per-day card stays at /share.svg.
SHARE_PNG = base64.b64decode(
"""
iVBORw0KGgoAAAANSUhEUgAABLAAAAJ2CAMAAAB4notuAAADAFBMVEX/9ub/9NX/8Nz58OH/7tz879325tbq1sn/1nj/zYLl0cb/
0Wb8z2XfvH/arXa1mJPza0Omd3brZ0XnZUfjY0bfYEncXknZXkjXXErVW03SWkmhX13OV1DOV0nJVkfHVEvEUVC/UUe9T0u8Tky4
TFK3TEiyS0exSUuvSEutRlGtRkmoRkmnQ0yjQkqgQkmfP0yZRE+aP0mZPkqXPUqXPEmRO0mSOU6SOUWOOEiLOEeKNziLNUqIOUaI
NjyHNT2GNENwPU9/NUqBNEKDMz17M0mDMUyCMj+AMUJ/MEN8MEh8Lz59MD18Lkl4MUl5LkF4LUJ3LEN3K0p0L0hvLkd0K0RuLEhz
KkZ0KkFvKUZwKEZvKEVuJ0VtJ0ZsJkZrJUdnK0ZlKUZmKEhfJ0VoJUhdJUVoJEdmI0hhI0laI0ZjIUliIElgIElfH0peHkpdHUta
IEhbHUtaHUpZHEpYHEpUI0NSIUNUH0VNIEJVHUhPHUVVG0lTGklRGkhQGUhNG0ZOGUhNGUdMGEdGIUBHHUBFHEBHG0NAGj5KGEZG
GERAGUA7GD1IF0ZGF0ZFFkVDFkVCFkRBFUQ/FUM8FkE+FEM8FEM7E0M5Fz03Fjo4FUA5E0M4E0I1FTo0FDw0Ez8yEzouEzY2EkI1
EkE0EkEyEUAxEUAwEEAwEjstETstED8sEDstEjcsETYrEDcsDz8rDz4qETUpEDUqDz0pDzspDzYnDzQpDj0oDjwoDjsnDjsnDjon
DjYnDTkmDzMmDjclDjQlDjEmDTkmDTglDTklDTglDTckDTclDTUkDTQjDTQiDTAkDDYjDDYjDDUiDDUiDDQhDDQiDDIhDDMhDDAh
CzIdDikgDDMgDDAfDC4gCzIgCzEfCzIfCzEfCy4eCy8dCy0cCyscCi0bCiwaCisaCSoZCSsZCSoZCSkYCSkYCSgXCSgXCSYXCSUW
CSUWCSQXCCcWCCcWCCYWCCQUCh0VCCYVCCUUCCUVCCQUCCQSCBwUByQTByQTByMSByMSByIRBxsQBhpsZfZyAACN8klEQVR42u3d
DbwV5Z0n+GPO9ZxMwT2VUpFAIYoCBhG8iLwYUAsFIxGiEC8dE8QAEfAljY63BYxrkpsQg0m0ZTIR0+0QEdM42x076cn29Ez3MPsy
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
""")


def share_svg(result, day_index=None):
    """A 1200x630 share card for one day, drawn from the same forecast:
    gradient saturates with the score, cloud bands track the layers, the
    sun sits at the compass direction. No coordinates ever appear on it.

    With no day named it follows the dashboard/briefing rollover: once
    tonight's window ends the default card is tomorrow's call, not a
    stale leave-by for an evening already gone. An explicit day=0..6
    still draws exactly that day. The pill honours the thunderstorm
    veto like every other surface — a card must never say GO into a
    storm the agent itself vetoed."""
    if day_index is None:
        day_index = 0
        try:
            if (len(result["week"]) > 1 and datetime.now(timezone.utc)
                    > datetime.fromisoformat(
                        result["week"][0]["best_end_iso"])):
                day_index = 1
        except (KeyError, TypeError, ValueError):
            pass
    t = result["week"][day_index]
    s = t["score"] / 100
    def mix(a, b):
        return "rgb(%s)" % ",".join(str(round(a[i] + (b[i] - a[i]) * s)) for i in range(3))
    c = t["clouds"]
    sun_x = round(120 + 960 * max(0, min(1, (t["compass_degrees"] - 180) / 120)))
    storm_veto = bool((t.get("storm") or {}).get("veto"))
    decision = ("SKIP" if storm_veto else
                "GO" if t["score"] >= 60 else
                "MAYBE" if t["score"] >= 40 else "SKIP")
    verdict = "Stay in — thunderstorm veto" if storm_veto else t["verdict"]
    label = xml_escape(result["location"]["label"])
    phrase = xml_escape(t["phrase"]["en"][:64])
    return f"""<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="630" viewBox="0 0 1200 630" font-family="system-ui,-apple-system,sans-serif">
<defs><linearGradient id="sky" x1="0" y1="0" x2="0" y2="1">
<stop offset="0" stop-color="{mix((72,86,112),(34,14,80))}"/>
<stop offset=".52" stop-color="{mix((126,130,140),(168,42,91))}"/>
<stop offset=".82" stop-color="{mix((172,168,158),(247,140,60))}"/>
<stop offset="1" stop-color="{mix((150,140,128),(255,196,86))}"/>
</linearGradient>
<radialGradient id="sun"><stop offset="0" stop-color="#fffbe8"/>
<stop offset=".55" stop-color="#ffe29a"/><stop offset="1" stop-color="#ffaa3c" stop-opacity="0"/>
</radialGradient></defs>
<rect width="1200" height="630" fill="url(#sky)"/>
<ellipse cx="600" cy="150" rx="720" ry="42" fill="#ffffff" opacity="{c['high'] / 130:.2f}"/>
<ellipse cx="600" cy="285" rx="720" ry="54" fill="#ffb096" opacity="{c['mid'] / 120:.2f}"/>
<circle cx="{sun_x}" cy="470" r="120" fill="url(#sun)" opacity="{max(.15, 1 - c['low'] / 120):.2f}"/>
<ellipse cx="600" cy="455" rx="720" ry="66" fill="#342a4c" opacity="{c['low'] / 115:.2f}"/>
<rect y="520" width="1200" height="110" fill="#140823" opacity=".72"/>
<text x="64" y="96" font-size="44" font-weight="800" fill="#ffffff">🌇 Golden Hour Coach</text>
<text x="64" y="140" font-size="27" fill="#ffffff" opacity=".88">{t['date']} · {label}</text>
<text x="64" y="330" font-size="150" font-weight="850" fill="#ffffff">{t['score']}<tspan font-size="52" opacity=".8">/100</tspan></text>
<rect x="66" y="362" width="150" height="54" rx="27" fill="#ffd166"/>
<text x="141" y="399" font-size="28" font-weight="850" text-anchor="middle" fill="#5b2140">{decision}</text>
<text x="238" y="399" font-size="34" font-weight="700" fill="#ffffff">{xml_escape(verdict)}</text>
<text x="64" y="472" font-size="30" fill="#ffffff">Sunset {t['sunset']} · best {xml_escape(t['best_window'])} · face {t['compass_degrees']}° {t['compass']} · leave by {t['leave_by']}</text>
<text x="64" y="572" font-size="27" font-style="italic" fill="#ffe3a3">🏎️ “{phrase}”</text>
<text x="64" y="608" font-size="21" fill="#ffffff" opacity=".75">A personal agent on a Fly Sprite · data: Open-Meteo</text>
</svg>"""

# ---- Box journal via Sprites connector gateway (Sprite never holds token) ----
def _gateway(provider="box"):
    # Box keeps its env override for local testing; other providers are
    # discovered the same way. The gateway attaches the credential, so
    # no connector key ever enters this Sprite.
    if provider == "box":
        gw = os.environ.get("CONNECTOR_GATEWAY_URL", "").rstrip("/")
        if gw:
            return gw
    try:
        import subprocess
        out = subprocess.run(["/.sprite/bin/sprite-env", "connectors", "find", provider],
                             capture_output=True, text=True, timeout=15).stdout
        return json.loads(out)["connector"]["gateway_base_url"].rstrip("/")
    except Exception:
        return ""

# ---- Deepgram voice via Sprites connector (key never on the Sprite) ----
# /api/speak voices the F1 phrase and the briefing with Aura-2 through
# the connector gateway. If the connector is ever unavailable the page
# falls back to the browser's own speechSynthesis, so nothing breaks.
# Returns (audio, reason): reason names why there is no audio, so a
# rate-limited or empty request is never misreported as "not
# authorised" to an agent reading the error.
_speak_lock = threading.Lock()
_speak_last = [0.0]
def deepgram_speak(text):
    # Public endpoint: cap length and rate so it cannot be farmed as a
    # free TTS proxy against the connector's credit.
    text = " ".join(str(text).split())[:600]
    if not text:
        return None, "empty_text"
    gw = _gateway("deepgram")
    if not gw:
        return None, "not_authorised"
    with _speak_lock:
        now = time.time()
        if now - _speak_last[0] < 2:
            return None, "rate_limited"
        _speak_last[0] = now
    body = json.dumps({"text": text}).encode()
    req = urllib.request.Request(
        gw + "/v1/speak?model=aura-2-thalia-en&encoding=mp3",
        data=body, method="POST",
        headers={"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=30) as r:
        return r.read(), None

def _box_upload(gw, name, content):
    import uuid
    boundary = uuid.uuid4().hex
    attrs = json.dumps({"name": name, "parent": {"id": "0"}})
    body = (f"--{boundary}\r\nContent-Disposition: form-data; name=\"attributes\"\r\n\r\n{attrs}\r\n"
            f"--{boundary}\r\nContent-Disposition: form-data; name=\"file\"; filename=\"{name}\"\r\n"
            f"Content-Type: application/json\r\n\r\n").encode() + content + \
           f"\r\n--{boundary}--\r\n".encode()
    headers = {"Content-Type": f"multipart/form-data; boundary={boundary}"}
    try:
        req = urllib.request.Request(gw + "/upload/files/content", data=body,
                                     method="POST", headers=headers)
        with urllib.request.urlopen(req, timeout=30) as r:
            return r.status
    except urllib.error.HTTPError as e:
        if e.code == 409:
            fid = json.loads(e.read())["context_info"]["conflicts"]["id"]
            req = urllib.request.Request(gw + f"/upload/files/{fid}/content", data=body,
                                         method="POST", headers=headers)
            with urllib.request.urlopen(req, timeout=30) as r:
                return r.status
        raise

def save_journal(entry, source="manual"):
    # The save button is public, so guard the journal (and the Box
    # upload behind it) against spam: a manual re-save of the same
    # day's same score within 30 minutes is a no-op that reports
    # itself honestly instead of appending another copy. The daily
    # agent's own saves always go through — refreshing the record
    # is its job. The lock keeps concurrent saves from interleaving
    # appends or racing two uploads of the same file.
    with _journal_lock:
        if source == "manual":
            rows = _journal_rows()
            if rows:
                last = rows[-1]
                try:
                    age = (datetime.now(TZ) - datetime.fromisoformat(
                        last.get("saved_at", ""))).total_seconds()
                except (ValueError, TypeError):
                    age = None
                if (age is not None and 0 <= age < 1800
                        and last.get("date") == entry.get("date")
                        and last.get("score") == entry.get("score")):
                    return {"saved_via": "already saved — deduped",
                            "deduped": True,
                            "file": f"golden-hour-{entry['date']}.json"}
        entry = dict(entry, saved_by=source,
                     saved_at=datetime.now(TZ).isoformat(timespec="seconds"))
        with open(JOURNAL, "a", encoding="utf-8") as f:
            f.write(json.dumps(entry, ensure_ascii=False) + "\n")
        gw = _gateway()
        if gw:
            name = f"golden-hour-{entry['date']}.json"
            try:
                status = _box_upload(gw, name, json.dumps(entry, ensure_ascii=False, indent=2).encode())
                # Box is the agent's long-term memory, not a dump:
                # a human-readable latest briefing and a journal
                # index (memory + file list) live beside the raw
                # evening JSON, refreshed on every save.
                brief = (f"Golden Hour Coach — {entry['date']}\n"
                         f"Score {entry.get('score')}/100 · {entry.get('verdict')}\n"
                         f"Sunset {entry.get('sunset')} · face {entry.get('compass_degrees')}° {entry.get('compass')}\n"
                         f"Best window {entry.get('best_window')} · leave by {entry.get('leave_by')}\n"
                         f"Saved by {source} at {entry['saved_at']}\n")
                _box_upload(gw, "golden-hour-latest.txt", brief.encode())
                index = {"memory": journal_memory(),
                         "evenings": [r.get("date") for r in history(60)],
                         "updated_at": entry["saved_at"],
                         "updated_by": source}
                _box_upload(gw, "golden-hour-journal-index.json",
                            json.dumps(index, ensure_ascii=False, indent=2).encode())
                return {"saved_via": "box-connector", "status": status,
                        "file": name,
                        "also_in_box": ["golden-hour-latest.txt",
                                        "golden-hour-journal-index.json"]}
            except Exception as e:
                return {"saved_via": "local (Box upload failed)",
                        "box_error": type(e).__name__, "file": name}
        return {"saved_via": "local"}

def _journal_rows():
    """Every journal row in file order, malformed lines skipped."""
    rows = []
    try:
        with open(JOURNAL, encoding="utf-8") as f:
            for line in f:
                try:
                    row = json.loads(line)
                except Exception:
                    continue
                if isinstance(row, dict):
                    rows.append(row)
    except FileNotFoundError:
        pass
    return rows

def history(limit=14):
    rows = _journal_rows()
    seen = {}
    for r in rows:  # last entry per date wins; skip malformed rows
        if isinstance(r.get("date"), str):
            seen[r["date"]] = r
    return [seen[k] for k in sorted(seen)[-limit:]][::-1]

def journal_memory():
    """The agent remembers: streaks and personal bests from its journal.

    Self-audit grades noon-vs-recheck accuracy; this is the longer memory
    — how many evenings it has called GO, the best sky it has ever scored,
    whether good evenings are running in a streak, and whether the last
    week is trending kinder than the week before. Pure journal arithmetic,
    home location only, no extra API call. A streak counts consecutive
    calendar days ending at the latest entry, so a gap in the journal
    breaks it honestly instead of inflating it."""
    by_date = {}
    for r in _journal_rows():
        if isinstance(r.get("date"), str) and isinstance(
                r.get("score"), (int, float)):
            by_date[r["date"]] = round(r["score"])  # last entry wins
    days = sorted(by_date)
    if not days:
        return {"days": 0, "go_days": 0, "best": None, "go_streak": 0,
                "recent_avg": None, "summary": (
                    "No journal memory yet — the first entry starts "
                    "the streak.")}
    scores = [by_date[d] for d in days]
    best_date = max(days, key=lambda d: by_date[d])
    streak = 0
    cursor = date.fromisoformat(days[-1])
    while by_date.get(cursor.isoformat(), 0) >= 60:
        streak += 1
        cursor -= timedelta(days=1)
    recent = scores[-7:]
    recent_avg = round(sum(recent) / len(recent))
    prior = scores[-14:-7]
    trend = ""
    if len(prior) >= 3:
        delta = recent_avg - round(sum(prior) / len(prior))
        trend = (f" The last {len(recent)} evenings average "
                 f"{recent_avg}/100, "
                 + (f"{delta} kinder than the week before." if delta >= 5
                    else f"{-delta} harsher than the week before."
                    if delta <= -5 else "about level with the week before."))
    go_days = sum(1 for v in scores if v >= 60)
    summary = (f"{len(days)} evenings remembered, {go_days} called GO; "
               f"best sky so far {by_date[best_date]}/100 on {best_date}"
               + (f"; on a {streak}-evening GO streak." if streak >= 2
                  else ".") + trend)
    return {"days": len(days), "go_days": go_days,
            "best": {"date": best_date, "score": by_date[best_date]},
            "go_streak": streak, "recent_avg": recent_avg,
            "summary": summary}

_BOX_CACHE = []  # last good Box listing; a gateway hiccup must not
# flip the proof strip to "No Box archive yet" when files exist.

def box_meta():
    """Live Box evidence: names, sizes, modified times of journal files."""
    global _BOX_CACHE
    gw = _gateway()
    if not gw:
        return list(_BOX_CACHE)
    try:
        data = _get(gw + "/2.0/folders/0/items?fields=name,modified_at,size&limit=100")
        rows = [{"name": e["name"], "size": e.get("size"),
                 "modified_at": e.get("modified_at")}
                for e in data.get("entries", [])
                if e.get("name", "").startswith("golden-hour-")]
        if rows:
            _BOX_CACHE = rows
        return rows or list(_BOX_CACHE)
    except Exception:
        return list(_BOX_CACHE)

def box_files():
    return [e["name"] for e in box_meta()]

def daily_agent():
    """The agent's daily routine, no human in the loop: at 12:30 local it
    scores the sunset and journals it to Box, then 60 minutes before sunset
    it re-checks with fresh data and refreshes the same day's journal entry
    — so the record (and the page) reflects the latest sky, not just noon's."""
    while True:
        try:
            now = datetime.now(TZ)
            today_str = now.strftime("%Y-%m-%d")
            rows = history(30)
            done = {r.get("date") for r in rows if r.get("saved_by") == "daily-agent"}
            rechecked = {r.get("date") for r in rows
                         if r.get("saved_by") == "pre-sunset-recheck"}
            if now.hour * 60 + now.minute >= 12 * 60 + 30 and today_str not in done:
                save_journal(assess()["today"], source="daily-agent")
            elif today_str not in rechecked:
                sunset_dt = datetime.fromisoformat(assess()["today"]["sunset_iso"])
                if sunset_dt - timedelta(minutes=60) <= now < sunset_dt:
                    with _lock:  # force a fresh fetch, not the noon cache
                        _caches.pop((round(LAT, 2), round(LON, 2), TZ_NAME), None)
                    save_journal(assess()["today"], source="pre-sunset-recheck")
        except Exception:
            pass
        time.sleep(900)

PAGE = r"""<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Golden Hour Coach 🌇</title>
<meta name="description" content="A personal agent on a Fly Sprite: scores today's sunset, points your compass, plans the ride, teaches one F1 phrase, journals to Box.">
<meta property="og:title" content="Golden Hour Coach 🌇">
<meta property="og:description" content="My personal agent living on a Fly Sprite — sunset score, compass direction, viewing spot, F1 phrase, Box journal via a Sprites connector.">
<meta property="og:type" content="website">
<link rel="canonical" href="__ORIGIN__/">
<meta property="og:url" content="__ORIGIN__/">
<meta property="og:image" content="__ORIGIN__/share.png">
<meta property="og:image:type" content="image/png">
<meta property="og:image:width" content="1200">
<meta property="og:image:height" content="630">
<meta property="og:image:alt" content="Golden Hour Coach — an autonomous agent on a Fly Sprite that scores tonight's sunset">
<meta name="twitter:card" content="summary_large_image">
<meta name="twitter:image" content="__ORIGIN__/share.png">
<script type="application/ld+json">
{"@context":"https://schema.org","@type":"WebApplication","name":"Golden Hour Coach","url":"__ORIGIN__/","sameAs":["https://github.com/golden-hour-coach/golden-hour-coach","https://bsky.app/profile/golden-hour-coach.bsky.social/post/3n645vti3h22n"],"description":"A personal agent on a Fly Sprite: scores today's sunset 0-100, points your compass, plans the ride, teaches one F1 English commentary phrase, and journals the evening.","applicationCategory":"WeatherApplication","operatingSystem":"Any","offers":{"@type":"Offer","price":"0","priceCurrency":"USD"},"featureList":["Sunset score with transparent breakdown","Exact compass direction to face","Bike-reachable viewing spot and leave-by time","7-day sunset forecast","Daily F1 English commentary phrase","Agent journal"]}
</script>
<meta name="theme-color" content="#8a2a5b">
<link rel="manifest" href="/manifest.webmanifest">
<link rel="alternate" type="text/plain" href="/llms.txt" title="Agent guide (llms.txt)">
<link rel="alternate" type="application/atom+xml" href="/journal.xml" title="Agent journal (Atom)">
<link rel="apple-touch-icon" href="/icon.svg">
<meta name="mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-status-bar-style" content="black-translucent">
<meta name="apple-mobile-web-app-title" content="Golden Hour">
<link rel="icon" href="/icon.svg">
<style>
*{box-sizing:border-box}body{font-family:system-ui,-apple-system,sans-serif;color:#fff;margin:0;min-height:100vh;line-height:1.5;
background:radial-gradient(900px 520px at 50% -120px,rgba(255,183,3,.28),transparent 62%),linear-gradient(180deg,#120722 0%,#2b0f3f 34%,#5c1d4b 58%,#8f3a36 82%,#b85c2e 100%);background-attachment:fixed}
.wrap{max-width:1040px;margin:0 auto;padding:24px 22px 52px}
/* Dusk instrument panel: a serif display face (no webfont to download),
   solid warm-white type instead of gradient text, and one memorable
   motif — the horizon line the whole page is about. */
h1,.verdict,.call .head,.card h2,.phrase{font-family:"Iowan Old Style","Palatino Linotype",Palatino,Georgia,serif}
h1{margin:0;font-size:clamp(36px,6vw,52px);font-weight:700;letter-spacing:-.01em;line-height:1.08;
color:#fff7e8;text-wrap:balance}
.eyebrow{display:inline-flex;gap:7px;align-items:center;font-size:13px;font-weight:650;
background:rgba(0,0,0,.28);border:1px solid rgba(255,209,102,.55);color:#ffd166;
border-radius:99px;padding:5px 13px;margin-bottom:14px}
/* The horizon motif, made deliberate: a half-sun sitting ON a clearly
   lit horizon line, with a soft reflection under it. The old 34px disc
   on a near-invisible line read as a rendering glitch under the title,
   especially on phones where the rule was only 18px tall. */
.horizon-rule{position:relative;height:38px;margin:4px 0 2px}
.horizon-rule:before{content:"";position:absolute;left:0;right:0;bottom:12px;height:1.5px;
background:linear-gradient(90deg,transparent,rgba(255,209,102,.55) 14%,rgba(255,170,92,.95) 42%,#ffe9c4 50%,rgba(255,170,92,.95) 58%,rgba(255,209,102,.55) 86%,transparent)}
.horizon-rule:after{content:"";position:absolute;left:50%;bottom:0;width:120px;height:11px;
transform:translateX(-50%);border-radius:50%;filter:blur(5px);
background:radial-gradient(ellipse at 50% 0%,rgba(255,190,90,.55),transparent 70%)}
.horizon-rule i{position:absolute;left:50%;bottom:12px;width:48px;height:24px;transform:translateX(-50%);
border-radius:48px 48px 0 0;background:radial-gradient(circle at 50% 100%,#fffbe8 0%,#ffd166 55%,rgba(255,138,92,.9) 100%);
box-shadow:0 -8px 34px 8px rgba(255,170,70,.5)}
::selection{background:#ffd166;color:#5b2140}
button,.day,.swatch{-webkit-tap-highlight-color:transparent}
button:active{transform:scale(.98)}
.eyebrow i{width:7px;height:7px;border-radius:50%;background:#7bf1a8;box-shadow:0 0 9px #7bf1a8;animation:pulse 2.2s infinite}
@keyframes pulse{50%{opacity:.35}}
.sub{opacity:.94;margin:6px 0 16px;font-size:17px;max-width:820px}
/* Sticky section nav: the page is one long evening plan, so a slim glass
   bar stays pinned and shows where you are in it. */
.secnav{position:sticky;top:10px;z-index:40;display:flex;gap:4px;align-items:center;justify-content:flex-start;
background:rgba(18,7,34,.93);backdrop-filter:blur(16px) saturate(1.2);
border:1px solid rgba(255,209,102,.4);border-radius:99px;padding:5px;margin:0 0 16px;
box-shadow:0 12px 34px rgba(20,4,40,.45),inset 0 1px 0 rgba(255,255,255,.22);
overflow-x:auto;scrollbar-width:none;-webkit-overflow-scrolling:touch}
.secnav::-webkit-scrollbar{display:none}
.secnav a{flex:none;color:#ffe9c4;text-decoration:none;font-size:13.5px;font-weight:650;
padding:6px 13px;border-radius:99px;-webkit-tap-highlight-color:transparent}
.secnav a.on{background:#ffd166;color:#5b2140}
.navstatus{margin-left:auto;flex:none;font-size:12.5px;color:#f3e3cb;padding-right:10px;white-space:nowrap}
.navstatus b{color:#ffd166;font-weight:700}
@media(max-width:640px){.navstatus{display:none}.wrap .eyebrow{white-space:nowrap;font-size:11px;padding:5px 10px}.eyebrow .eyebrow-auto{display:none}.eyebrow .eyebrow-agent{text-transform:capitalize}.navlong{display:none}}@media(max-width:380px){.secnav{-webkit-mask-image:linear-gradient(90deg,#000 93%,transparent);mask-image:linear-gradient(90deg,#000 93%,transparent)}}
@media(max-width:360px){.wrap .eyebrow{font-size:10px;padding:5px 8px;gap:5px}}
.secnav a:focus-visible{outline:2px solid #fff;outline-offset:2px}
@media(hover:hover){.secnav a:not(.on):hover{background:rgba(255,209,102,.22)}}
/* 30-second tour: the page is long and its best proof (the journal) sits
   at the bottom, so one tap walks a first-time visitor through the five
   stops that matter, highlighting each card as it goes. */
.tourbtn{flex:none;background:transparent;color:#ffd166;border:1px solid rgba(255,209,102,.65);
font-size:13px;font-weight:700;padding:5px 12px}
@media(hover:hover){.tourbtn:hover{background:rgba(255,209,102,.18)}}
.tourbox{position:fixed;left:50%;transform:translateX(-50%);bottom:16px;z-index:60;
width:min(560px,calc(100vw - 28px));background:rgba(18,7,34,.97);
border:1px solid rgba(255,209,102,.65);border-radius:18px;padding:14px 16px;
box-shadow:0 18px 50px rgba(10,2,24,.65),inset 0 1px 0 rgba(255,255,255,.18)}
.tourbox b{color:#ffd166;font-size:15px}
.tourbox p{margin:4px 0 10px;font-size:14.5px;line-height:1.5}
.tourrow{display:flex;align-items:center;gap:8px}
.tourrow span{margin-right:auto;font-size:12.5px;opacity:.8;font-variant-numeric:tabular-nums}
.tourrow button{padding:8px 16px;font-size:14px}
.tourrow .tournext{background:linear-gradient(135deg,#ffd166,#ff9e5e);color:#4a1430;font-weight:800}
.tourrow .tourskip{background:transparent;color:#ffe9c4;border:1px solid rgba(255,233,196,.4)}
.card.tour-on{outline:2px solid #ffd166;outline-offset:3px}
.card{scroll-margin-top:74px}
/* Reserved height: the strip is in the first paint as a placeholder and
   the live Box counts swap in without shoving the nav and call card down
   (the old hidden-then-pop strip shifted the whole first screen). */
.boxproof{display:block;min-height:40px;margin:0 0 12px;padding:9px 13px;border:1px solid rgba(255,209,102,.45);border-radius:14px;background:rgba(24,10,42,.5);color:#ffe9b8;font-size:13px;line-height:1.45;text-decoration:none}
@media(max-width:640px){.boxproof{min-height:77px}}
.boxproof[hidden],.tourbox[hidden]{display:none}
.boxproof b{color:#ffd166}
.noscript-note{display:block;margin:0 0 12px;padding:11px 14px;border:1px solid rgba(255,209,102,.55);border-radius:14px;background:rgba(24,10,42,.55);color:#ffe9b8;font-size:14px;line-height:1.55}
.noscript-note b{color:#ffd166}.noscript-note a{color:#ffd166;font-weight:650}
.loop{display:grid;grid-template-columns:repeat(4,1fr);gap:9px;margin:0 0 20px}
.loop div{background:rgba(12,5,24,.42);border:1px solid rgba(255,255,255,.26);border-radius:16px;padding:11px 13px;font-size:13px;line-height:1.45}
.loop b{display:block;font-size:14px;color:#ffd166;margin-bottom:2px}
#advice{text-align:left;max-width:560px;margin:10px auto;padding-left:22px;line-height:1.55}
#advice li{margin:7px 0}
@media(max-width:640px){.tourbtn{order:-1;padding:5px 6px;font-size:11.5px}.secnav{gap:1px;padding:4px}.secnav a{padding:6px 5px;font-size:11.5px}.secnav{margin-bottom:10px}.wrap{padding:14px 14px 42px}.loop{grid-template-columns:1fr 1fr}.sub{font-size:15px;line-height:1.45;margin:4px 0 10px}h1{font-size:32px}.eyebrow{margin-bottom:8px;font-size:12.5px}.horizon-rule{height:24px;margin:0}.horizon-rule i{width:36px;height:18px}}
.card{background:linear-gradient(165deg,rgba(24,10,42,.62),rgba(24,10,42,.42));backdrop-filter:blur(16px) saturate(1.15);
border:1px solid rgba(255,255,255,.30);border-radius:24px;padding:22px;margin:16px 0;
box-shadow:0 14px 44px rgba(20,4,40,.42),inset 0 1px 0 rgba(255,255,255,.28)}
.card h2{margin:2px 0 14px;font-size:19px}
.card.hero{border-color:rgba(255,209,102,.6);box-shadow:0 18px 54px rgba(60,10,40,.45),0 0 0 1px rgba(255,209,102,.25),inset 0 1px 0 rgba(255,255,255,.4)}
.hero{display:grid;grid-template-columns:190px 1fr 150px;gap:18px;align-items:start}
/* The advice column runs long; keep the score ring and compass beside it
   instead of centring them in a tall empty column. */
@media(min-width:641px){.hero>.gauge{align-self:start;margin:0 auto}
.hero>.gauge,.hero>div:last-child{position:sticky;top:84px}}
@media(max-width:640px){.hero{grid-template-columns:1fr;text-align:center}}
.gauge{position:relative;width:180px;height:180px;margin:auto}
.gauge svg{transform:rotate(-90deg)}
.gauge .num{position:absolute;inset:0;display:grid;place-items:center;font-size:52px;font-weight:800;text-shadow:0 3px 22px rgba(255,160,60,.55)}
.gauge .num small{font-size:16px;opacity:.8}
.verdict{font-size:26px;font-weight:700}.muted{opacity:.94}
.big{font-size:20px;font-weight:650}
.count{font-size:30px;font-weight:800;font-variant-numeric:tabular-nums}
.peakglow{margin-top:12px;text-align:left}
.peakbars{display:flex;gap:3px;align-items:flex-end;height:64px;margin:8px 0 4px;border-bottom:1px solid rgba(255,255,255,.4)}
.peakbars i{flex:1;min-height:3px;border-radius:4px 4px 0 0;background:linear-gradient(180deg,#ffd166,#ff7b54);opacity:.55;display:block}
.peakbars i.peak{opacity:1;outline:2px solid #fff}
.peakbars i.sunsetbar{background:#fff}
.peakscale{display:flex;justify-content:space-between;font-size:12px}
.nowphase{margin-top:10px;padding:10px 14px;border-radius:12px;background:rgba(255,209,102,.14);border:1px solid rgba(255,209,102,.45);line-height:1.5}
.grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr));gap:12px}
.stat{background:rgba(0,0,0,.18);border-radius:16px;padding:14px}
.stat b{display:block;font-size:22px;margin-top:2px}
.bar{height:9px;background:rgba(255,255,255,.22);border-radius:99px;overflow:hidden;margin:6px 0 12px}
.bar i{display:block;height:100%;background:linear-gradient(90deg,#ffd166,#ff7b54);border-radius:99px}
.cloudline{display:flex;gap:10px;align-items:flex-end;margin-top:14px}
.cloudhour{flex:1;text-align:center;font-size:12.5px}
.cloudhour .cols{display:flex;gap:3px;align-items:flex-end;justify-content:center;height:92px;
border-bottom:1px solid rgba(255,255,255,.4);padding:0 4px}
.cloudhour .cols i{width:26%;min-height:2px;border-radius:4px 4px 0 0;display:block}
.cloudhour.sunset .cols{background:rgba(255,209,102,.22);border-radius:10px 10px 0 0}
.legend{font-size:12.5px;margin-top:8px}.legend i{display:inline-block;width:10px;height:10px;border-radius:3px;margin:0 4px 0 12px}
.whatif{margin-top:16px;border-top:1px solid rgba(255,255,255,.22);padding-top:12px}
.whatif ul{list-style:none;padding:0;margin:8px 0 0}
.whatif li{display:flex;justify-content:space-between;gap:12px;padding:6px 0;border-bottom:1px solid rgba(255,255,255,.12)}
.whatif li:last-child{border-bottom:0}.whatif .flip{color:#ffd166;font-weight:800}
.trigger{margin-top:14px;background:rgba(255,209,102,.14);border:1px solid rgba(255,209,102,.45);border-radius:14px;padding:12px 14px}
.ridehome,.fogfrost,.glare,.ground,.meteor,.snow,.barometer,.uv,.thermal,.daylight,.optical,.sundisc,.planets,.darksky,.moonrise,.declination,.horizon{margin:12px 0;border-radius:16px;padding:13px 15px;line-height:1.55;background:linear-gradient(180deg,rgba(20,16,60,.35),rgba(0,0,0,.18));border:1px solid rgba(160,170,255,.45)}
.ridehome ul,.fogfrost ul,.glare ul,.ground ul,.meteor ul,.snow ul,.barometer ul,.uv ul,.thermal ul,.daylight ul,.optical ul,.sundisc ul,.planets ul,.darksky ul,.moonrise ul,.declination ul,.horizon ul{margin:8px 0 0;padding-left:20px}
.barospark{display:flex;align-items:flex-end;gap:6px;height:44px;margin:10px 0 2px}
.barospark i{flex:1;border-radius:4px 4px 0 0;background:linear-gradient(180deg,#ffd98a,#f08a4b);min-height:4px}
.barospark i.now{background:linear-gradient(180deg,#fff3c4,#ff6b9d);outline:1px solid rgba(255,255,255,.7)}
.contingency{margin:12px 0;border-radius:16px;padding:13px 15px;line-height:1.55;background:rgba(0,0,0,.18);border:1px solid rgba(255,255,255,.35)}
.branch{display:flex;gap:10px;margin-top:10px}
.branch .tag{flex:0 0 auto;font-weight:800;background:rgba(255,209,102,.22);border:1px solid rgba(255,209,102,.55);border-radius:99px;padding:2px 11px;height:fit-content;white-space:nowrap}
.branch .cond{font-weight:700}
.week{display:grid;grid-template-columns:repeat(auto-fit,minmax(104px,1fr));gap:10px}
.day{background:rgba(0,0,0,.18);border-radius:16px;padding:12px;text-align:center}
.day.best{outline:2px solid #ffd166}.day{cursor:pointer}.day.sel{background:rgba(255,209,102,.35)}.day b{font-size:26px;display:block}
.cityrow{display:grid;grid-template-columns:110px 1fr 118px;gap:12px;align-items:center;
padding:9px 0;border-bottom:1px solid rgba(255,255,255,.12)}
.cityrow:last-child{border-bottom:0}.cityrow .bar{margin:0}
.cityrow.best .cityname{color:#ffd166;font-weight:800}
.cityrow .citymeta{text-align:right;font-variant-numeric:tabular-nums}
@media(max-width:640px){.cityrow{grid-template-columns:84px 1fr 96px}}
button{background:#fff;color:#7a2e5a;border:0;border-radius:99px;padding:11px 20px;font-weight:750;cursor:pointer;font-size:15px}
button:disabled{opacity:.45;cursor:default;transform:none}
.actions{display:flex;flex-wrap:wrap;gap:8px;margin-top:18px}
.actions button{background:rgba(255,255,255,.14);color:#fff;border:1px solid rgba(255,255,255,.42);font-size:14px;padding:9px 16px;font-weight:650}
.actions button.primary{background:linear-gradient(135deg,#ffd166,#ff9e5e);color:#4a1430;border:1px solid transparent;font-weight:800;font-size:15px;padding:11px 22px;box-shadow:0 6px 18px rgba(255,158,94,.35)}
.actions button:focus-visible{outline:2px solid #ffd166;outline-offset:2px}
@media(hover:hover){.actions button:hover{background:rgba(255,255,255,.24)}.actions button.primary:hover{background:linear-gradient(135deg,#ffd98a,#ffab73)}}
.loc{display:flex;flex-wrap:wrap;gap:8px;align-items:center;margin:0 0 4px}
@media(max-width:640px){.loc{flex-wrap:nowrap;overflow-x:auto;padding-bottom:6px;scrollbar-width:none}
.loc::-webkit-scrollbar{display:none}.loc button{flex:none}#locstatus{flex:0 0 72%}}
.loc button{padding:8px 14px;font-size:13.5px;background:rgba(12,5,24,.42);color:#fff;
border:1px solid rgba(255,255,255,.45)}
.loc button.on{background:#fff;color:#7a2e5a}
.phrase{font-size:23px;font-weight:700;line-height:1.35}
.quiz{display:flex;flex-wrap:wrap;gap:8px;margin:12px 0 6px}
.quiz button{background:rgba(255,255,255,.18);color:#fff;border:1px solid rgba(255,255,255,.5);
font-size:14.5px;padding:9px 16px}
.quiz button.correct{background:#2e9e5b;border-color:#2e9e5b}
.quiz button.wrong{background:rgba(190,40,40,.75);border-color:transparent}
.review{margin-top:18px;border-top:1px solid rgba(255,255,255,.22);padding-top:12px}
.review .item{display:flex;flex-wrap:wrap;gap:8px;align-items:center;
padding:8px 0;border-bottom:1px solid rgba(255,255,255,.12)}
.review .item:last-child{border-bottom:0}
.review .en{font-weight:700}
.review button{background:rgba(255,255,255,.18);color:#fff;
border:1px solid rgba(255,255,255,.5);font-size:13px;padding:6px 12px}
.review .meaning{flex-basis:100%}
ul{margin:8px 0;padding-left:20px;line-height:1.65}
a{color:#ffe3a3}.hist{font-size:14px;line-height:1.9}
.plan{list-style:none;margin:6px 0 14px;padding:0}
.plan li{display:flex;gap:14px;align-items:baseline;padding:9px 0;border-bottom:1px solid rgba(255,255,255,.16)}
.plan li:last-child{border-bottom:0}
.plan time{font-weight:800;font-variant-numeric:tabular-nums;min-width:52px}
.kit{margin:4px 0 14px;border-top:1px solid rgba(255,255,255,.22);padding-top:12px}
.kitgrid{display:grid;grid-template-columns:1fr 1fr;gap:8px;margin-top:10px}
@media(max-width:640px){.kitgrid{grid-template-columns:1fr}}
.kititem{display:flex;gap:10px;align-items:flex-start;background:rgba(0,0,0,.18);
border-radius:14px;padding:10px 12px;cursor:pointer;line-height:1.45}
.kititem input{width:18px;height:18px;margin-top:2px;accent-color:#ffd166;flex:none}
.kititem em{font-style:normal;font-size:11.5px;font-weight:800;color:#ffd166;
text-transform:uppercase;letter-spacing:.5px}
.kititem.done{opacity:.55}.kititem.done b{text-decoration:line-through}
.call{display:grid;grid-template-columns:172px 1fr;gap:20px;align-items:start;
background:linear-gradient(135deg,rgba(255,209,102,.20),rgba(24,10,42,.66) 46%,rgba(24,10,42,.48));
border-color:rgba(255,209,102,.55)}
.calldecision{display:flex;flex-direction:column;align-items:center;justify-content:center;gap:7px;text-align:center;
background:rgba(0,0,0,.28);border:1px solid rgba(255,255,255,.24);border-radius:16px;padding:16px 12px}
.callscore.maybe{color:#ffe9c4;text-shadow:0 3px 18px rgba(255,220,170,.35)}
.callscore.skip{color:#c9b3d9;text-shadow:none}
.callscore{font-size:46px;line-height:1;font-weight:850;font-variant-numeric:tabular-nums;color:#ffd166;text-shadow:0 3px 22px rgba(255,160,60,.45)}
.calllabel{font-size:13px;color:#e8d9c8;display:flex;align-items:center;gap:7px}.calllabel::before{content:"";width:7px;height:7px;border-radius:50%;background:#ffd166;box-shadow:0 0 8px rgba(255,209,102,.8);flex:none}.callscore small{font-size:17px;opacity:.9}.calldate{font-size:13px;opacity:.95;text-wrap:balance;line-height:1.4}.callplace{font-size:13px;font-weight:700;color:#ffd166}
/* Score scale: where tonight sits against the SKIP/MAYBE/GO thresholds
   (40/60), so a bare 63 reads as "just inside GO", not just a number. */
.callscale{width:100%;margin-top:8px}
.cs-bar{position:relative;display:flex;gap:2px;height:8px}
.cs-bar i{display:block;height:100%;border-radius:99px}
.cs-skip{width:40%;background:rgba(255,255,255,.20)}
.cs-maybe{width:20%;background:rgba(255,209,102,.48)}
.cs-go{width:40%;background:linear-gradient(90deg,#ffd166,#ff7b54)}
.cs-bar b{position:absolute;top:-5px;width:3px;height:18px;border-radius:99px;background:#fff;
box-shadow:0 0 0 1px rgba(0,0,0,.35),0 2px 8px rgba(0,0,0,.45);transform:translateX(-50%);
opacity:0;transition:left .6s ease,opacity .3s ease}
.cs-labels{display:flex;margin-top:5px;font-size:10px;font-weight:700;letter-spacing:.08em;opacity:.88}
.cs-labels span:nth-child(1){width:40%;text-align:center}
.cs-labels span:nth-child(2){width:20%;text-align:center}
.cs-labels span:nth-child(3){width:40%;text-align:center}
/* Compact score breakdown inside the score rail: the rail used to end at
   the scale while the text column ran on, leaving a tall empty gradient
   slab on the left of the first screen. The five parts fill it with the
   one thing a judge asks next - where the points went. Phones keep the
   full breakdown further down instead, so the call still fits one screen. */
.callparts{width:100%;margin-top:9px;padding-top:10px;text-align:left;
border-top:1px solid rgba(255,255,255,.16)}
.callparts .cp-head{font-size:12px;font-weight:700;
opacity:.9;margin-bottom:7px}
.cprow{margin:6px 0}
.cprow .cp-top{display:flex;justify-content:space-between;gap:8px;
font-size:11.5px;line-height:1.35}
.cprow .cp-top b{font-variant-numeric:tabular-nums;white-space:nowrap}
.cprow .cp-bar{height:5px;border-radius:99px;margin-top:3px;
background:rgba(255,255,255,.16);overflow:hidden}
.cprow .cp-bar i{display:block;height:100%;border-radius:99px;
background:linear-gradient(90deg,#ffd166,#ff9e5e)}
.cprow.weak .cp-bar i{background:rgba(201,179,217,.75)}
.cprow.weak .cp-top{opacity:.88}
@media(max-width:640px){.callparts{display:none}}
/* Week's-best chip: on a MAYBE/SKIP evening the week's one great sunset
   used to sit buried in the week card, so a 30-second judge only saw the
   mediocre call. One gold line under the verdict names the best evening
   and previews it on tap; hidden when the displayed day already is it. */
.weekbest{display:inline-block;margin-top:11px;line-height:1.45;
padding:6px 14px;border-radius:99px;text-decoration:none;font-size:13.5px;
font-weight:700;color:#ffe9c4;background:rgba(255,209,102,.16);
border:1px solid rgba(255,209,102,.6);-webkit-tap-highlight-color:transparent}
.weekbest b{color:#ffd166;font-variant-numeric:tabular-nums;white-space:nowrap}
@media(hover:hover){.weekbest:hover{background:rgba(255,209,102,.3)}}
@media(max-width:640px){.weekbest{font-size:11.5px;padding:6px 9px}}
.weekbest[hidden]{display:none}
#callcard.nodata .weekbest{display:none}
/* Predicted-sky strip on the first screen: the call card was all numbers
   and text, and the simulated sky sat two cards down. A slim band painted
   from tonight's own palette (zenith to horizon), sun placed by compass
   bearing, high-cloud band by forecast cover — the evening at a glance,
   tapping through to the full Sky preview. */
.callsky{position:relative;display:block;height:72px;margin-top:12px;border-radius:14px;
overflow:hidden;border:1px solid rgba(255,255,255,.35);text-decoration:none;
background:linear-gradient(180deg,#2b0f3f,#8a2a5b 58%,#e3a85c);-webkit-tap-highlight-color:transparent}
/* All three cloud layers ride the strip, same colours as the full Sky
   preview below: white high cirrus, pink mid cloud, dark low bank. */
.callsky::before,.sky::before{content:"";position:absolute;inset:0;z-index:1;pointer-events:none;
background:linear-gradient(180deg,rgba(28,10,48,.5),rgba(70,30,70,.16) 45%,rgba(60,20,40,.24) 78%,rgba(24,10,38,.42))}
/* The first-screen strip carries the same veil as the tall preview, but
   at 72px it muted a GO evening's palette to grey-white — the strip is
   the judge's first sight of the predicted sky, so its veil is lighter.
   Band colour/opacity still follow the score, so a SKIP evening stays
   grey; only the dark overlay lifts. */
.callsky::before{background:linear-gradient(180deg,rgba(28,10,48,.26),rgba(70,30,70,.07) 45%,rgba(60,20,40,.1) 78%,rgba(24,10,38,.3))}
/* Wide judge screens: 1040px left half of a 1920px monitor as empty
   gradient. Widen only past 1600px so laptop/phone layouts are untouched. */
@media(min-width:1600px){.wrap{max-width:1180px}}
.callsky .cs-band{z-index:0;position:absolute;left:-6%;right:-6%;top:14%;height:10px;border-radius:99px;
background:rgba(255,255,255,.85);filter:blur(5px);opacity:0}
.callsky .cs-band.mid{top:38%;height:12px;background:rgba(255,176,150,.9)}
.callsky .cs-band.low{top:auto;bottom:9px;height:14px;background:rgba(40,30,64,.95);filter:blur(4px)}
.callsky .cs-sun{z-index:1;position:absolute;bottom:3px;width:34px;height:34px;border-radius:50%;
background:radial-gradient(circle,#fffdf2 0%,#ffedb3 52%,rgba(255,190,80,.85) 68%,rgba(255,170,60,0) 82%);
transform:translateX(-50%);box-shadow:0 0 30px 10px rgba(255,180,70,.5)}
/* Horizon silhouette the sun sets behind, so the strip reads as a sky
   over land instead of a gradient bar. */
.callsky::after{content:"";z-index:1;position:absolute;left:0;right:0;bottom:0;height:11px;
background:linear-gradient(180deg,rgba(24,10,38,0),rgba(24,10,38,.88) 55%,#180a26);
border-radius:50% 50% 0 0/100% 100% 0 0}
.callsky span{position:absolute;z-index:2;left:10px;bottom:8px;max-width:calc(100% - 20px);
white-space:nowrap;overflow:hidden;text-overflow:ellipsis;font-size:12.5px;font-weight:700;color:#fff;
padding:3px 10px;border-radius:99px;background:rgba(20,8,35,.55);
border:1px solid rgba(255,255,255,.22);text-shadow:0 1px 4px rgba(0,0,0,.6)}
@media(hover:hover){.callsky:hover{border-color:rgba(255,209,102,.75)}}
@media(max-width:640px){.callsky{height:50px;margin-top:8px}.callsky span{font-size:11.5px}.weekbest{margin-top:8px}.callfacts{margin-top:10px}}
#callcard.nodata .callsky{display:none}
.callfacts{display:grid;grid-template-columns:repeat(4,1fr);gap:8px;margin-top:14px}
.callfact{background:rgba(0,0,0,.26);border:1px solid rgba(255,255,255,.20);border-radius:14px;padding:9px 11px;min-width:0}
.callfact span{display:block;font-size:12px;opacity:.82}.callfact b{display:block;font-size:16px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
/* Mini compass in the Face fact: "247° SW" is a number to decode; the
   needle shows the direction at a glance, N at the top, gold tip on
   tonight's sunset bearing. Same bearing as the big dial below. */
.callfact.face{position:relative;padding-right:46px}
.callfact.tap{cursor:pointer;-webkit-tap-highlight-color:transparent}
.callfact.tap:focus-visible{outline:2px solid #ffd166;outline-offset:2px}
@media(hover:hover){.callfact.tap:hover{border-color:rgba(255,209,102,.65);background:rgba(255,209,102,.12)}}
/* Where + try-yours, on the first screen: the four facts said when and
   which way, but not where to stand, and the location picker sat below
   the fold — a judge could miss that this works for their own sky. */
.callwhere{display:flex;flex-wrap:wrap;gap:8px 12px;align-items:center;
justify-content:space-between;margin-top:8px;padding:9px 11px;border-radius:14px;
background:rgba(0,0,0,.22);border:1px solid rgba(255,209,102,.35);font-size:14.5px}
.callwhere b{color:#ffd166}
.callwhere button{padding:8px 16px;font-size:13.5px;background:linear-gradient(135deg,#ffd98a,#ffab73);
color:#5b2140;-webkit-tap-highlight-color:transparent}
.callwhere button.on,.callwhere button:disabled{background:rgba(255,209,102,.25);color:#ffe9c4;cursor:default}
@media(hover:hover){.callwhere button:not(:disabled):hover{background:linear-gradient(135deg,#ffe3a3,#ffb98a)}}
#callwhereText{flex:1 1 180px;min-width:0}
.callwhere button{flex:none}
@media(max-width:640px){.callwhere{flex-direction:column;align-items:stretch}
#callwhereText{flex:none;line-height:1.45}
.callwhere button{width:100%;padding:10px 16px}}
#trystatus{flex-basis:100%;font-size:12.5px}
#trystatus:empty{display:none}
.facedial{position:absolute;right:8px;top:50%;width:30px;height:30px;
transform:translateY(-50%);pointer-events:none}
/* Tonight on one line: the evening as a horizon track — leave, the best
   window as a lit band, sunset, the predicted peak-glow minute above the
   line, and a live "now" dot in the place's own timezone, so a judge
   sees where tonight stands without doing clock arithmetic. */
.calltl{margin-top:14px;min-height:98px}
.tl-head{display:flex;justify-content:space-between;gap:12px;align-items:baseline;
font-size:12.5px;margin-bottom:20px}
.tl-head span{opacity:.85}.tl-head b{color:#ffd166;font-variant-numeric:tabular-nums;text-align:right}
.tl-track{position:relative;height:10px;border-radius:99px;
background:linear-gradient(90deg,#ffe3a3,#ffb35c 42%,#ff7b54 68%,#8a3a6e);
box-shadow:inset 0 0 0 1px rgba(255,255,255,.35),0 4px 14px rgba(20,4,40,.35)}
.tl-dim{position:absolute;top:0;height:100%;background:rgba(24,10,44,.52)}
.tl-dim.l{left:0;border-radius:99px 0 0 99px}
.tl-dim.r{right:0;border-radius:0 99px 99px 0}
.tl-band{position:absolute;top:-3px;height:16px;border-radius:99px;
background:rgba(255,243,196,.55);box-shadow:inset 0 0 0 1.5px #fff3c4,0 0 14px rgba(255,209,102,.45)}
/* A SKIP evening's window is still timed, but it must not glow like the
   prize: grey-lilac, no halo, peak diamond to match. */
.tl-band.muted{background:rgba(196,188,214,.28);box-shadow:inset 0 0 0 1.5px rgba(214,206,232,.75)}
.tl-peak.muted{background:#cfc8e2;border-color:#4a4266}
.tl-peaklabel.muted{color:#cfc8e2}
.tl-tick{position:absolute;top:-4px;width:2px;height:18px;border-radius:99px;
background:#fff;box-shadow:0 0 0 1px rgba(0,0,0,.35);transform:translateX(-50%)}
.tl-peak{position:absolute;top:-7px;width:11px;height:11px;background:#fff3c4;
border:1.5px solid #7a2e5a;transform:translateX(-50%) rotate(45deg);border-radius:2px}
.tl-now{position:absolute;top:50%;width:15px;height:15px;border-radius:50%;
background:#fff;border:3px solid #5b2140;transform:translate(-50%,-50%);
box-shadow:0 2px 8px rgba(0,0,0,.5);opacity:0;transition:left .6s ease,opacity .3s ease}
.tl-label{position:absolute;top:16px;transform:translateX(-50%);text-align:center;
font-size:11px;line-height:1.35;opacity:.92;white-space:nowrap}
.tl-label b{display:block;font-size:12px;font-variant-numeric:tabular-nums}
.tl-label.first{transform:none;text-align:left}
.tl-label.last{transform:translateX(-100%);text-align:right}
.tl-peaklabel{position:absolute;bottom:20px;transform:translateX(-50%);
font-size:11px;white-space:nowrap;color:#ffe3a3;font-variant-numeric:tabular-nums}
/* Phones: memory/self-audit lines wrap to many lines in the narrow call
   column and push the decision down — the journal card carries the same
   memory, so the call card keeps only the decision on small screens. */
@media(max-width:640px){#memory,#selfaudit{display:none}#evolution{min-height:168px!important}}
/* No-data state: the reserved memory/evolution/self-audit lines keep the
   card from jumping while loading, but when the forecast is unreachable
   they would leave a tall hollow card as the first screen. Collapse
   them, dim the empty horizon track and scale, and offer a retry in
   place — an honest small card beats a big empty one. */
#callcard.nodata #memory,#callcard.nodata #evolution,#callcard.nodata #selfaudit{display:none}
#callcard.nodata .calltl{display:none}
#callcard.nodata .cs-bar{opacity:.45}
#callcard.nodata .callscore{font-size:34px;opacity:.75}
.retrybtn{margin-left:8px;padding:4px 14px;border-radius:99px;border:1px solid rgba(255,209,102,.7);
background:rgba(255,209,102,.16);color:#ffd166;font:inherit;font-size:13px;font-weight:700;cursor:pointer;
-webkit-tap-highlight-color:transparent}
@media(hover:hover){.retrybtn:hover{background:rgba(255,209,102,.3)}}
@keyframes shimmer{50%{opacity:.45}}
#callcard.loading .pill,#callcard.loading .callscore,#callcard.loading .callfact b{animation:shimmer 1.4s ease-in-out infinite}
.pill{font-size:21px;font-weight:850;letter-spacing:1px;padding:10px 20px;border-radius:99px;
background:#ffd166;color:#5b2140;white-space:nowrap}
.pill.maybe{background:linear-gradient(135deg,#ffe9c4,#f2c98a);
box-shadow:inset 0 1px 0 rgba(255,255,255,.7),0 4px 14px rgba(242,201,138,.28)}
.pill.skip{background:rgba(0,0,0,.4);color:#fff}
.call .head{font-size:19px;font-weight:700}
#memory,#selfaudit{font-size:13.5px;line-height:1.55;opacity:.92}
/* The agent's notebook: memory, forecast evolution and self-audit are
   three separate entries, so each gets the same divider and gold label
   instead of running together as one paragraph of small print. */
#memory{margin-top:14px;border-top:1px solid rgba(255,255,255,.22);padding-top:10px}
#selfaudit{margin-top:12px;border-top:1px solid rgba(255,255,255,.22);padding-top:10px}
.nb-label{color:#ffd166;font-weight:750}
.evolution{font-size:14px;margin-top:12px;border-top:1px solid rgba(255,255,255,.22);padding-top:10px}
.evo-track{display:flex;flex-wrap:wrap;gap:7px;align-items:center;margin-top:8px}
.evo-point{background:rgba(0,0,0,.2);border:1px solid rgba(255,255,255,.28);
border-radius:99px;padding:5px 11px;font-size:13px;font-variant-numeric:tabular-nums}
.evo-point b{color:#ffd166}.evo-arrow{opacity:.75}
/* Phones: stack the call card. The old 112px score rail stretched the
   full height of the text column, leaving a tall empty slab with the
   score stranded at the bottom and the fact boxes too narrow for the
   best-window times. Decision becomes a horizontal strip on top. */
@media(max-width:640px){.call{grid-template-columns:1fr;gap:9px;padding:12px}
.calldecision{flex-direction:row;flex-wrap:wrap;justify-content:center;column-gap:16px;row-gap:4px;padding:9px 12px}
.calldate,.callplace,.callscale{flex-basis:100%}
.callscore{font-size:34px}.call .head{font-size:18px}
.callfacts{grid-template-columns:1fr 1fr}.callfact{padding:8px 10px}.callfact b{font-size:15px;white-space:normal;overflow:visible;text-overflow:clip;line-height:1.3}
.tl-label{font-size:10.5px}.tl-head{font-size:12px;margin-bottom:30px}
.calltl{min-height:108px}.tl-peaklabel{font-size:10.5px}
.pill{font-size:18px;padding:8px 16px}}
.sky{position:relative;height:190px;border-radius:18px;overflow:hidden;
border:1px solid rgba(255,255,255,.35)}
.sky .band{z-index:0;position:absolute;left:-6%;right:-6%;border-radius:99px;filter:blur(7px)}
.sky .sun-disc{z-index:1;position:absolute;width:56px;height:56px;border-radius:50%;
background:radial-gradient(circle,#fffbe8 0%,#ffe29a 55%,rgba(255,170,60,0) 78%);
transform:translate(-50%,50%);box-shadow:0 0 46px 18px rgba(255,180,70,.55)}
.sky .horizon{z-index:1;position:absolute;left:0;right:0;bottom:0;height:16%;
margin:0;padding:0;border:0;border-radius:0;
background:linear-gradient(180deg,rgba(20,8,35,0),rgba(20,8,35,.78))}
.sky .face{z-index:2;position:absolute;bottom:10px;left:12px;font-size:13px;font-weight:750;
padding:3px 10px;border-radius:99px;background:rgba(20,8,35,.55);
border:1px solid rgba(255,255,255,.22)}
.twilight{margin-top:14px;border-top:1px solid rgba(255,255,255,.22);padding-top:12px}
.twilight .strip{display:flex;height:14px;border-radius:99px;overflow:hidden;margin:10px 0 8px;
border:1px solid rgba(255,255,255,.35)}
.twilight .strip i{display:block;height:100%}
.twilight .phases{display:flex;flex-wrap:wrap;gap:6px 16px;font-size:14px;line-height:1.5}
.twilight .phases b{font-variant-numeric:tabular-nums}
.palette{display:flex;gap:8px;margin-top:12px}
.swatch{flex:1;border-radius:14px;padding:34px 8px 8px;cursor:pointer;text-align:center;
border:1px solid rgba(255,255,255,.35);font-size:12px;line-height:1.45;
text-shadow:0 1px 5px rgba(0,0,0,.75)}
.swatch b{display:block;font-size:13px}
@media(max-width:640px){.palette{flex-wrap:wrap}.swatch{min-width:29%}}
.colourclock{margin-top:14px}
.ccstrip{display:flex;border-radius:14px;overflow:hidden;border:1px solid rgba(255,255,255,.35)}
.ccphase{flex:1;padding:26px 4px 7px;text-align:center;font-size:11.5px;line-height:1.4;
text-shadow:0 1px 5px rgba(0,0,0,.8);min-width:0}
.ccphase b{display:block;font-size:12.5px;white-space:nowrap}
.ccphase.peak{box-shadow:inset 0 0 0 2.5px #fff}
@media(max-width:640px){.ccstrip{flex-wrap:wrap}.ccphase{min-width:31%}}
.budget{margin:4px 0 14px;border-top:1px solid rgba(255,255,255,.22);padding-top:12px}
.budgetbtns{display:flex;flex-wrap:wrap;gap:8px;margin:10px 0}
.budgetbtns button{background:rgba(255,255,255,.18);color:#fff;border:1px solid rgba(255,255,255,.5);font-size:14px;padding:8px 16px}
.budgetbtns button.on{background:#ffd166;color:#5b2140;border-color:#ffd166}
.budgetdetail{background:rgba(0,0,0,.18);border-radius:14px;padding:12px 14px;line-height:1.55}
.spotrank{margin:10px 0 4px;font-size:13px;line-height:1.5}
.spotrow{display:flex;align-items:center;gap:8px;margin:5px 0}
.spotrow .nm{flex:0 0 38%}
.spotrow .bar{flex:1;height:8px;border-radius:99px;background:rgba(255,255,255,.18);overflow:hidden}
.spotrow .bar i{display:block;height:100%;border-radius:99px;background:rgba(255,255,255,.45)}
.spotrow.top .bar i{background:#ffd166}
.spotrow.top .nm{font-weight:700}
.rainbow{margin:4px 0 12px;border-radius:16px;padding:13px 15px;line-height:1.55;
background:linear-gradient(90deg,rgba(255,90,90,.20),rgba(255,209,102,.20),rgba(90,220,140,.18),rgba(90,160,255,.20),rgba(180,110,255,.20));
border:1px solid rgba(255,255,255,.4)}
.rainbow .bar{margin:8px 0 6px}.rainbow .bar i{background:linear-gradient(90deg,#ff5a5a,#ffd166,#5adc8c,#5aa0ff,#b46eff)}
.camera{margin:4px 0 12px;border-radius:16px;padding:13px 15px;line-height:1.55;
background:rgba(0,0,0,.18);border:1px solid rgba(255,209,102,.45)}
.camrow{display:grid;grid-template-columns:150px 1fr;gap:4px 12px;padding:7px 0;
border-bottom:1px solid rgba(255,255,255,.12)}
.camrow:last-of-type{border-bottom:0}
.camrow .set{font-weight:800;font-variant-numeric:tabular-nums;white-space:nowrap}
@media(max-width:640px){.camrow{grid-template-columns:1fr}.camrow .set{white-space:normal}}
html,body{overflow-x:clip}
.sun{animation:float 5s ease-in-out infinite;display:inline-block}
@keyframes float{50%{transform:translateY(-6px)}}
@media(hover:hover){button:hover{transform:translateY(-1px)}.swatch:hover{transform:translateY(-2px)}}
.loc #focusbtn{border-style:dashed;color:#ffd166}
.loc #focusbtn[aria-pressed="true"]{background:#ffd166;color:#5b2140;border-style:solid}
:focus-visible{outline:3px solid #ffd166;outline-offset:3px;border-radius:8px}
.skiplink{position:absolute;left:-9999px;top:0;background:#ffd166;color:#5b2140;font-weight:700;padding:10px 16px;border-radius:0 0 12px 0;z-index:99}
.skiplink:focus{left:0}
.day:focus-visible,.swatch:focus-visible{outline-offset:-3px}
/* Focus view: the agent has grown twenty-plus deep-dive watches; one tap
   folds them away so the call, score, compass, countdown and plan are
   the whole page. Nothing is removed - toggling back restores every box,
   and the choice is remembered on this device only. */
body.focus #glare,body.focus #ridehome,body.focus #fogfrost,body.focus #ground,
body.focus #snow,body.focus #barometer,body.focus #uv,body.focus #thermal,
body.focus #daylight,body.focus #optical,body.focus #sundisc,body.focus #planets,
body.focus #darksky,body.focus #moonrise,body.focus #declination,body.focus #horizon,
body.focus #clouddrift,body.focus #lensdew,body.focus #smokehaze,body.focus #mirror,
body.focus #meteor,body.focus #aurora,body.focus #iss,body.focus #firststars{display:none!important}
@media (prefers-reduced-motion:reduce){
 .sun,.eyebrow i,#callcard.loading .pill,#callcard.loading .callscore,#callcard.loading .callfact b{animation:none}
 .cs-bar b{transition:none}
 button:hover,.swatch:hover{transform:none}
 *{transition:none!important;scroll-behavior:auto!important}
}
/* Print field sheet: one tap turns the dashboard into a paper plan you can
   take to the spot — call, score, compass, countdown, timeline, kit
   checkboxes and stats on white, no ink-hungry gradient, no buttons, no
   deep-dive watches, nothing after the stats grid. */
@media print{
 @page{margin:12mm}
 body{background:#fff;color:#111;min-height:0}
 .wrap{max-width:none;padding:0}
 .secnav,.tourbox,.loc,.loop,.eyebrow,.horizon-rule,.weekbest,button,input[type=range],#dawncard,#stats~.card,.wrap>p.muted:last-child,
 #glare,#ridehome,#fogfrost,#ground,#snow,#barometer,#uv,#thermal,#daylight,
 #optical,#sundisc,#planets,#darksky,#moonrise,#declination,#horizon,
 #clouddrift,#lensdew,#smokehaze,#mirror,#meteor,#aurora,#iss,#firststars,
 #remindStatus,#wakeStatus,#feedStatus,.sky,.palette,#paletteNote{display:none!important}
 .card{background:#fff;border:1px solid #999;box-shadow:none;backdrop-filter:none;
  border-radius:14px;padding:14px 16px;margin:10px 0;break-inside:avoid}
 .muted{color:#333;opacity:1}
 a{color:#111}
 .stat,.kititem,.budgetdetail,.contingency,.camera,.rainbow,.nowphase,.trigger,.calldecision,.callfact{
  background:#f2f2f2;border-color:#bbb}
 .bar{background:#ddd}
 .plan li,.whatif li{border-bottom-color:#ccc}
 .pill{border:2px solid #111}
 .cs-skip{background:#ccc}.cs-maybe{background:#e8c96a}.cs-go{background:#f08a4b}.cs-bar b{background:#111;box-shadow:none}
 .callparts{border-top-color:#bbb}.cprow .cp-bar{background:#ddd}.cprow .cp-bar i{background:#555}
 .facedial circle{stroke:#555}.facedial text{fill:#111}
 .tl-head b,.tl-peaklabel{color:#111}.tl-now{display:none}
 #evolution,#memory,#selfaudit{min-height:0!important}
 .hero svg text{fill:#111}
 #score{color:#111!important;text-shadow:none!important}#arc{stroke:#555!important}
 .kititem em{color:#111}
 .peakbars{border-bottom-color:#999}
 .cloudhour .cols{border-bottom-color:#999}
}
</style>
<a class="skiplink" href="#callcard">Skip to tonight's call</a>
<div class="wrap">
<div class="eyebrow"><i></i><span><span class="eyebrow-auto">Autonomous </span><span class="eyebrow-agent">agent</span> on a Fly Sprite<span id="proof"></span></span></div>
<h1>Golden Hour Coach</h1>
<div class="horizon-rule" aria-hidden="true"><i></i></div>
<p class="sub">An agent that runs itself: every day it scores tonight's sunset, tells you
whether it's worth going out, which way to face and when to leave — then writes the evening
into its journal. No human in the loop.</p>
<noscript><div class="noscript-note"><b>JavaScript is off, so the live dashboard can't paint itself</b> — but the agent is still running. Tonight's call in plain text: <a href="/briefing.txt">/briefing.txt</a> · machine-readable: <a href="/api/today">/api/today</a> · its journal: <a href="/journal.xml">/journal.xml</a> · guide for other agents: <a href="/llms.txt">/llms.txt</a>. Enable JavaScript for the full score, compass, sky preview and evening plan.</div></noscript>
<a class="boxproof" id="boxproof" href="#journalcard" aria-live="polite">📦 <b>Journaled by the agent itself</b> — daily entries saved with no human in the loop → Journal</a>
<nav class="secnav" aria-label="Page sections">
 <a href="#callcard" class="on" id="navtonight">Tonight</a><a href="#skycard">Sky</a><a href="#plancard">Plan</a><a href="#weekcard">Week</a><a href="#phrasecard">F1<span class="navlong"> phrase</span></a><a href="#journalcard">Journal</a><button class="tourbtn" id="tourbtn" onclick="startTour()">▶ <span class="navlong">30-second </span>tour</button><span class="navstatus" id="navstatus">self-runs daily <b>12:30</b> · rechecks before sunset</span>
</nav>
<div class="tourbox" id="tourbox" hidden role="dialog" aria-label="Guided tour">
<b id="tourtitle"></b><p id="tourtext"></p>
<div class="tourrow"><span id="tourstep"></span><button class="tourskip" onclick="endTour()">Skip tour</button><button class="tournext" id="tournext" onclick="nextTour()">Next →</button></div>
</div>
<div class="card call loading" id="callcard" aria-live="polite">
 <div class="calldecision"><div class="pill maybe" id="decision">···</div>
 <div class="callscore" id="callscore">—<small>/100</small></div>
 <div class="calldate" id="calldate">Tonight</div><div class="callplace" id="callplace">Demo location</div>
 <div class="callscale" aria-hidden="true"><div class="cs-bar"><i class="cs-skip"></i><i class="cs-maybe"></i><i class="cs-go"></i><b id="callmarker"></b></div><div class="cs-labels"><span>SKIP</span><span>MAYBE</span><span>GO</span></div></div><div class="callparts" id="callparts"></div></div>
 <div style="min-width:0"><div class="calllabel" id="calllabel">The agent's call for today</div>
 <div class="head" id="callhead">Reading tonight's sky…</div><div class="muted" id="calldetail">Layered cloud, visibility and air data are being read now — scored the same transparent way the agent scores every evening at 12:30, then checked again before sunset.</div>
 <a class="callsky" id="callsky" href="#skycard" aria-label="Tonight's predicted sky, simulated from the forecast palette — open the full sky preview"><i class="cs-band" id="callskyBand"></i><i class="cs-band mid" id="callskyBandMid"></i><i class="cs-band low" id="callskyBandLow"></i><i class="cs-sun" id="callskySun"></i><span id="callskyLabel">Tonight's predicted sky</span></a>
 <a class="weekbest" id="weekbest" href="#weekcard" hidden></a>
 <div class="callfacts" id="callfacts" aria-label="Tonight at a glance"><div class="callfact"><span>Sunset</span><b>—</b></div><div class="callfact"><span>Leave by</span><b>—</b></div><div class="callfact"><span>Face</span><b>—</b></div><div class="callfact"><span>Best window</span><b>—</b></div></div>
 <div class="callwhere"><span id="callwhereText">Picking tonight's viewing spot…</span><button id="trybtn" onclick="useMyLocation(this)">Use my location</button><span class="muted" id="trystatus" aria-live="polite"></span></div>
 <div class="calltl" id="calltl"><div class="tl-head"><span id="tl-title">Tonight, on one line</span><b id="tl-now"></b></div><div class="tl-track" id="tl-track"></div></div>
 <div class="muted" id="memory" style="min-height:3em"></div>
 <div class="evolution" id="evolution" style="min-height:140px"></div>
 <div class="muted" id="selfaudit" style="min-height:4.5em"></div></div>
</div>

<div class="loop" aria-label="How the agent runs itself">
 <div><b>12:30 daily</b>It wakes itself and reads layered-cloud, visibility and air data.</div>
 <div><b>Scores &amp; decides</b>A transparent 0–100 sunset score and a GO / MAYBE / SKIP call.</div>
 <div><b>Plans your evening</b>Compass bearing, viewing spot, leave-by minute, kit list.</div>
 <div><b>Journals to Box</b>Saves the evening via the connector gateway — token stays out.</div>
</div>
<div class="loc" id="locbar">
 <button onclick="useMyLocation(this)">Use my location</button>
 <button onclick="preset(this,51.51,-0.13,'Europe/London','London')">London</button>
 <button onclick="preset(this,40.71,-74.01,'America/New_York','New York')">New York</button>
 <button onclick="preset(this,35.68,139.69,'Asia/Tokyo','Tokyo')">Tokyo</button>
 <button onclick="preset(this,-33.87,151.21,'Australia/Sydney','Sydney')">Sydney</button>
 <button class="on" onclick="preset(this,null,null,null,'Demo location')">Demo location</button>
 <button id="focusbtn" aria-pressed="false" title="Hide the deep-dive watches; keep the call, score, compass, countdown and plan" onclick="toggleFocus(this)">Focus view</button>
 <span class="muted" id="locstatus">Showing the demo location — try yours; coordinates are rounded, never stored or journalled.</span>
</div>

<div class="card hero">
 <div class="gauge"><svg width="180" height="180">
  <circle cx="90" cy="90" r="78" fill="none" stroke="rgba(255,255,255,.25)" stroke-width="14"/>
  <circle id="arc" cx="90" cy="90" r="78" fill="none" stroke="#ffd166" stroke-width="14"
   stroke-linecap="round" stroke-dasharray="490" stroke-dashoffset="490"/></svg>
  <div class="num"><span id="score">…</span></div></div>
 <div><div class="verdict" id="verdict"></div><p class="muted" id="meta"></p>
  <p class="big" id="spot"></p><p class="muted" id="spotwhy" style="margin-top:-8px"></p>
  <div class="spotrank" id="spotrank"></div>
  <p class="muted" id="ridewind" style="margin-top:-4px"></p>
  <p class="muted" id="storm" aria-live="polite"></p>
  <p class="muted" id="confidence"></p><ul id="advice"></ul></div>
 <div style="text-align:center">
  <svg width="140" height="140" viewBox="0 0 140 140">
   <circle cx="70" cy="70" r="64" fill="rgba(0,0,0,.18)" stroke="rgba(255,255,255,.4)"/>
   <text x="70" y="22" fill="#fff" text-anchor="middle" font-weight="700">N</text>
   <text x="70" y="128" fill="#fff" text-anchor="middle">S</text>
   <text x="122" y="75" fill="#fff" text-anchor="middle">E</text>
   <text x="18" y="75" fill="#fff" text-anchor="middle">W</text>
   <g id="needle"><polygon points="70,16 78,70 62,70" fill="#ffd166"/>
   <polygon points="70,124 78,70 62,70" fill="rgba(255,255,255,.45)"/></g>
   <g id="phoneMarker" style="display:none"><polygon points="70,2 76,14 64,14" fill="#7bf1a8"/></g>
   <circle cx="70" cy="70" r="6" fill="#fff"/></svg>
  <div class="muted" id="compass"></div>
  <p style="margin:10px 0 4px"><button id="livebtn" onclick="startLiveCompass(this)">🧭 Point my phone</button></p>
  <div class="muted" id="livecompass" aria-live="polite">On a phone, turn until the green marker meets the gold needle.</div></div>
</div>

<div class="card" id="skycard"><h2>🎨 Sky preview <span class="muted" style="font-size:13px">— simulated from today's cloud layers, not a photo</span></h2>
<div class="sky" id="sky" role="img" aria-label="Simulated preview of tonight's sunset sky from forecast cloud layers">
 <div class="band" id="bandHigh"></div><div class="band" id="bandMid"></div>
 <div class="sun-disc" id="skySun"></div><div class="band" id="bandLow"></div>
 <div class="horizon"></div><div class="face" id="skyFace"></div></div>
<div class="muted" id="skyCaption" style="margin-top:10px"></div>
<div class="palette" id="palette" role="group" aria-label="Predicted sunset colour palette, tap a swatch to copy its hex"></div>
<div class="muted" id="paletteNote" style="margin-top:8px"></div>
<div class="colourclock" id="colourclock" aria-live="polite"></div></div>

<div class="card"><h2>📸 Photo coach <span class="muted" style="font-size:13px">— tonight's shot list, from the same forecast</span></h2>
<div class="rainbow" id="rainbow" aria-live="polite"></div>
<div class="camera" id="camera" aria-live="polite"></div>
<div class="camera" id="shadow" aria-live="polite"></div>
<ul id="phototips"></ul></div>

<div class="card"><div class="muted">Best window countdown</div>
<div class="count" id="count">…</div><div class="muted" id="window"></div>
<div class="peakglow" id="peakglow"></div>
<div class="nowphase" id="nowphase" aria-live="polite">🤖 Right-now coach warming up…</div>
<svg viewBox="0 0 320 142" style="width:100%;max-width:460px;display:block;margin:8px auto 0" role="img" aria-label="Sun path from sunrise to sunset, golden hour highlighted">
 <path d="M25 115 A135 135 0 0 1 295 115" fill="none" stroke="rgba(255,255,255,.35)" stroke-width="3" stroke-dasharray="2 6" stroke-linecap="round"/>
 <path id="goldenArc" fill="none" stroke="#ffd166" stroke-width="8" stroke-linecap="round"/>
 <line x1="8" y1="115" x2="312" y2="115" stroke="rgba(255,255,255,.45)" stroke-width="1.5"/>
 <circle id="sunDot" r="9" fill="#fff7d6" stroke="#ffb703" stroke-width="3" cx="25" cy="115"/>
 <text id="sunriseLabel" x="25" y="136" fill="#fff" text-anchor="middle" font-size="13"></text>
 <text id="sunsetLabel" x="295" y="136" fill="#fff" text-anchor="middle" font-size="13"></text>
</svg>
<div class="muted" id="sunpathLabel" style="text-align:center"></div>
<div class="twilight" id="twilight"></div></div>

<div class="card" id="plancard"><h2 id="planTitle">🗓️ Tonight's plan <span class="muted" style="font-size:13px">— the agent's call, step by step</span></h2>
<div class="contingency" id="briefing" aria-live="polite"></div>
<button id="briefBtn" onclick="speakBriefing(this)">🔊 Hear the briefing</button>
<ol class="plan" id="plan"></ol>
<div class="kit" id="kit"></div>
<div class="budget" id="budget"></div>
<div class="contingency" id="contingency" aria-live="polite"></div>
<div class="glare" id="glare" aria-live="polite"></div>
<div class="ridehome" id="ridehome" aria-live="polite"></div>
<div class="fogfrost" id="fogfrost" aria-live="polite"></div>
<div class="ground" id="ground" aria-live="polite"></div>
<div class="snow" id="snow" aria-live="polite"></div>
<div class="barometer" id="barometer" aria-live="polite"></div>
<div class="uv" id="uv" aria-live="polite"></div>
<div class="thermal" id="thermal" aria-live="polite"></div>
<div class="daylight" id="daylight" aria-live="polite"></div>
<div class="optical" id="optical" aria-live="polite"></div>
<div class="sundisc" id="sundisc" aria-live="polite"></div>
<div class="planets" id="planets" aria-live="polite"></div>
<div class="darksky" id="darksky" aria-live="polite"></div>
<div class="moonrise" id="moonrise" aria-live="polite"></div>
<div class="declination" id="declination" aria-live="polite"></div>
<div class="horizon" id="horizon" aria-live="polite"></div>
<div class="horizon" id="clouddrift" aria-live="polite"></div>
<div class="horizon" id="lensdew" aria-live="polite"></div>
<div class="horizon" id="smokehaze" aria-live="polite"></div>
<div class="horizon" id="mirror" aria-live="polite"></div>
<div class="meteor" id="meteor" aria-live="polite"></div>
<div class="meteor" id="aurora" aria-live="polite"></div>
<div class="meteor" id="iss" aria-live="polite"></div>
<div class="planets" id="firststars" aria-live="polite"></div>
<div class="actions">
<button class="primary" id="remindBtn" onclick="scheduleReminder(this)">🔔 Remind me to leave</button>
<button onclick="copyPlan(this)">📋 Copy plan</button>
<button id="shareBtn" title="Share a short invite via your device share sheet — the link never carries your coordinates" onclick="sharePlan(this)">📤 Share plan</button>
<button onclick="downloadIcs(this)">🗓️ Add to calendar (.ics)</button>
<button onclick="subscribeFeed(this)">📆 Subscribe — GO evenings only</button>
<button title="Print a paper field sheet: call, score, compass, timeline and kit checklist on white" onclick="window.print()">🖨️ Print field sheet</button>
<button onclick="downloadShare(this)">🎴 Share card (.svg)</button>
<button id="wakeBtn" onclick="toggleWakeLock(this)">🔆 Keep screen awake</button>
</div>
<div class="muted" id="remindStatus" aria-live="polite" style="margin-top:8px"></div>
<div class="muted" id="wakeStatus" aria-live="polite" style="margin-top:8px"></div>
<div class="muted" id="feedStatus" aria-live="polite" style="margin-top:8px"></div>
<div class="muted" id="shareStatus" aria-live="polite" style="margin-top:8px"></div></div>

<div class="card" id="dawncard" style="display:none"><h2>🌅 Dawn patrol <span class="muted" id="dawnSubtitle" style="font-size:13px">— tonight's sunset vs tomorrow's sunrise, same formula</span></h2>
<div class="cityrow"><span class="cityname" id="dawnEveningLabel">🌇 Tonight</span>
<span class="bar"><i id="dawnTonightBar"></i></span>
<span class="citymeta" id="dawnTonightMeta"></span></div>
<div class="cityrow"><span class="cityname" id="dawnLabel">🌅 Tomorrow</span>
<span class="bar"><i id="dawnTomorrowBar"></i></span>
<span class="citymeta" id="dawnTomorrowMeta"></span></div>
<p style="margin:12px 0 4px"><b id="dawnHeadline"></b></p>
<div class="muted" id="dawnDetail"></div></div>

<div class="grid" id="stats"></div>

<div class="card"><h2>☁️ Why this score</h2><div id="parts"></div>
<div class="cloudline" id="cloudline" role="img" aria-label="Layered cloud cover each hour around sunset"></div>
<div class="legend muted">Cloud layers by hour:<i style="background:#ff7b54"></i>low (blocks the sun)<i style="background:#ffd166"></i>mid (catches colour)<i style="background:#fff"></i>high · 🌇 = sunset hour · ⛈️ = thunderstorm hour (safety veto)</div>
<div class="trigger" id="trigger" aria-live="polite"></div>
<div class="whatif" id="modelcheck" aria-live="polite"></div>
<div class="whatif"><b>🔀 What would change my mind</b>
<div class="muted" id="whatifhead" style="margin-top:4px"></div><ul id="whatif"></ul></div></div>

<div class="card" id="weekcard"><h2>📅 Next 7 days <span class="muted" style="font-size:13px">— tap a day to preview it</span></h2><div class="week" id="week"></div></div>

<div class="card" id="weekplancard" style="display:none"><h2>🗓️ Week planner <span class="muted" style="font-size:13px">— the agent budgets your evenings, not just tonight</span></h2>
<p style="margin:0 0 4px"><b id="weekPlanHeadline"></b></p>
<div class="muted" id="weekPlanDetail"></div>
<div id="weekPlanRanked" style="margin-top:10px"></div>
<p class="muted" id="weekPlanMethod" style="margin:10px 0 0"></p></div>

<div class="card"><h2>🌍 Tonight elsewhere <span class="muted" style="font-size:13px">— the same sky, scored in four cities</span></h2>
<p class="muted" style="margin-top:0">Curious who gets the best sunset tonight? The agent scores
London, New York, Tokyo and Sydney with the exact same formula and ranks them —
each city's own local date and sunset time, nothing about you involved.</p>
<p><button id="scanbtn" onclick="scanCities(this)">🔭 Scan tonight's skies</button></p>
<div id="cityscan" aria-live="polite"></div></div>

<div class="card" id="phrasecard"><h2>🏎️ F1 phrase for the ride</h2>
<p class="phrase" id="phrase"></p><p class="muted" id="phrase2"></p>
<button onclick="speak()">🔊 Hear it</button>
<div id="quizbox"><p style="margin:16px 0 0"><b>🎓 Quick check</b>
<span class="muted">— what does it mean? Translation stays hidden until you answer.</span></p>
<div class="quiz" id="quiz"></div>
<div class="muted" id="quizfeedback" aria-live="polite"></div></div>
<div class="review" id="reviewbox" style="display:none">
<p style="margin:0"><b>🔁 Review deck</b>
<span class="muted">— the last few days' phrases, back for a recall check.
Say the meaning in your head first, then reveal it. Miss today's quiz and
that phrase resurfaces here tomorrow.</span></p>
<div id="review"></div></div></div>

<div class="card"><h2>🌅 After sunset — teach the agent</h2>
<p class="muted">Saw the sky? Rate what you actually got. Ratings stay in your
browser only; the agent uses them to learn whether its forecast runs
optimistic or pessimistic for you, and shows a calibrated expectation.</p>
<p style="margin:10px 0 4px">Forecast for <b id="rateDate"></b>: <b id="rateForecast"></b>/100 ·
your rating: <b id="rateValue"></b>/100</p>
<input type="range" id="rateSlider" min="0" max="100" step="1" style="width:100%"
 aria-label="Rate the sunset you actually saw, 0 to 100"
 oninput="$('rateValue').textContent=this.value">
<p><button id="rateBtn" onclick="saveRating()">Save my rating</button></p>
<div class="muted" id="rateFeedback" aria-live="polite"></div></div>

<div class="card" id="journalcard"><h2>📓 Agent journal (Box connector)</h2>
<p class="muted">The agent runs itself daily at 12:30, re-checks 60 minutes before
sunset with fresh data, and saves the journal to Box — the Sprite never holds the Box token.</p>
<div class="hist" id="hist">…</div>
<p><button id="savebtn" onclick="save()">Score now &amp; save journal</button> <span class="muted" id="saved"></span></p></div>

<p class="muted" style="background:rgba(24,10,42,.45);border-radius:14px;padding:10px 14px">Data: Open-Meteo layered cloud + air quality · Built for Fly.io Hack-mas ·
<a href="/briefing.txt">plain-text briefing</a> · <a href="/llms.txt">agent guide</a> ·
<a href="https://github.com/golden-hour-coach/golden-hour-coach">source</a> ·
<a href="https://bsky.app/profile/golden-hour-coach.bsky.social/post/3n645vti3h22n">demo video</a></p>
</div>
<script>
let T=null,WEEK=[],BEST=null,LOC='',VISITOR=false,TICKING=false,SEL=0,DAWN=null,EVOLUTION=null,WEEKPLAN=null,BUDGET=null,AUDIT=null;
const $=id=>document.getElementById(id);
function stat(k,v){return `<div class="stat"><span class="muted">${k}</span><b>${v}</b></div>`}
function mix(a,b,t){return 'rgb('+a.map((v,i)=>Math.round(v+(b[i]-v)*t)).join(',')+')'}
function renderSky(){
 const s=T.score/100, c=T.clouds;
 // Dull grey-blue on a poor evening, saturated purple→pink→orange on a great one.
 $('sky').style.background='linear-gradient(180deg,'+
  mix([72,86,112],[34,14,80],s)+' 0%,'+mix([126,130,140],[168,42,91],s)+' 52%,'+
  mix([172,168,158],[247,140,60],s)+' 82%,'+mix([150,140,128],[255,196,86],s)+' 100%)';
 // Band thickness encodes cover too, not just opacity: a 97% sheet is a
 // deep layer, 20% is a wisp — fixed-height bands read as the same sky.
 const band=(id,top,h,rgba,pct)=>{const e=$(id);
  e.style.cssText=`top:${top}%;height:${Math.round(h*(0.3+0.95*pct/100))}px;background:${rgba};opacity:${(pct/100).toFixed(2)}`};
 // Band colour follows the score like the gradient does: fixed pink/white
 // bands made a SKIP 38 sheet glow like a fire-cloud evening under text
 // saying the colour is muted. Poor evenings get grey cloud, great ones
 // get the pink canvas.
 const tint=(grey,hot,a)=>'rgba('+grey.map((v,i)=>
  Math.round(v+(hot[i]-v)*s)).join(',')+','+a+')';
 band('bandHigh',10,26,tint([146,148,170],[255,255,255],.85),c.high);
 band('bandMid',36,34,tint([136,126,148],[255,176,150],.9),c.mid);
 band('bandLow',60,42,tint([56,56,66],[52,42,76],.95),c.low);
 const sun=$('skySun');
 sun.style.left=(10+80*Math.max(0,Math.min(1,(T.compass_degrees-180)/120)))+'%';
 sun.style.bottom='17%';
 // Every layer veils the disc, not just low cloud: a near-solid mid/high
 // sheet (100%/100%) used to leave a full-bright sun under text saying the
 // sheet mutes the colour. Opacity + soft focus scale with total cover.
 const veil=c.low/100+c.mid*0.004+c.high*0.0022;
 sun.style.opacity=Math.max(.12,1-veil).toFixed(2);
 sun.style.filter='blur('+Math.min(3,Math.max(0,(veil-.3)*5)).toFixed(1)+'px) saturate('+
  Math.max(.35,1-veil*.55).toFixed(2)+')';
 $('skyFace').textContent=`🧭 Face ${T.compass_degrees}° ${T.compass} ${T.compass_zh}`;
 const strip=$('callsky');
 if(strip){
  const stops=(T.palette&&T.palette.stops)||[];
  if(stops.length>1)strip.style.background='linear-gradient(180deg,'+
   stops.map((x,i)=>x.hex+' '+([0,38,62,84,100][i]??Math.round(i*100/(stops.length-1)))+'%').join(',')+')';
  const cs=$('callskySun');
  cs.style.left=sun.style.left;cs.style.opacity=Math.max(.38,parseFloat(sun.style.opacity)).toFixed(2);cs.style.filter=sun.style.filter;
  // Thickness follows cover as in the full preview: tonight's 97% high
  // sheet must look like a sheet on the first screen, not a faint stripe
  // over a clear gradient under text saying the colour is muted.
  const csBand=(id,pct,op,maxH,bg)=>{const e=$(id);
   e.style.opacity=(pct/100*op).toFixed(2);
   e.style.height=Math.round(3+maxH*pct/100)+'px';e.style.background=bg};
  // A 100%/100% canvas used to wash the whole 72px strip near-white:
  // two thick, near-opaque bands (white high + pale mid) covered the
  // palette gradient entirely, so a GO evening read grey. The canvas
  // catches colour, so the high band tints pink-white like the palette's
  // upper stop, and strip band opacity caps lower — thickness still
  // encodes cover, the gradient shows through, and a low score still
  // tints both bands grey.
  csBand('callskyBand',c.high,0.45,30,tint([146,148,170],[255,196,214],.8));
  csBand('callskyBandMid',c.mid,0.55,24,tint([136,126,148],[255,150,130],.9));
  csBand('callskyBandLow',c.low,0.9,26,tint([56,56,66],[40,30,64],.95));
  // The label pill is wide enough to sit on the sun it is labelling
  // (a 247° evening puts the disc mid-strip, right under the pill).
  // Shorten it and park it on the side away from the disc.
  const lbl=$('callskyLabel');
  lbl.textContent=`Predicted sky · face ${T.compass_degrees}° ${T.compass}`;
  const sunPct=parseFloat(cs.style.left)||50;
  lbl.style.left=sunPct<50?'auto':'10px';
  lbl.style.right=sunPct<50?'10px':'auto';
 }
 $('skyCaption').textContent=
  (T.fire_cloud==='high'?'Fire-cloud setup: expect the mid/high cloud to light up pink and orange after the sun drops.'
   :T.score>=60?'A colourful sky is likely — the cloud canvas should catch pink and gold near the horizon.'
   :T.score>=40?'Muted colours at best; any glow will hug the horizon for a few minutes.'
   :'A flat, grey evening is likely — the preview is honest about it.')
  +(c.low>=50?` Low cloud (${c.low}%) will probably hide the sun itself.`
    :(c.mid>=80&&c.high>=80)?` The near-solid mid/high sheet (mid ${c.mid}% · high ${c.high}%) veils the disc — expect a pale glow, not a sharp sun.`:'')
  +` Band thickness, opacity and colour show forecast high ${c.high}% · mid ${c.mid}% · low ${c.low}% cloud — grey on a poor evening, pink when the canvas will catch light.`;
 renderPalette();
}
function renderPalette(){
 const p=T.palette, box=$('palette');
 if(!p||!p.stops){box.innerHTML='';$('paletteNote').textContent='';return;}
 box.innerHTML=p.stops.map(s=>
  `<div class="swatch" role="button" tabindex="0" title="Copy ${s.hex}" `+
  `style="background:${s.hex}" onclick="copyHex(this,'${s.hex}')" `+
  `onkeydown="if(event.key==='Enter'||event.key===' '){event.preventDefault();copyHex(this,'${s.hex}')}"`+
  `><b>${s.name}</b>${s.tone}<br>${s.hex}</div>`).join('');
 $('paletteNote').textContent='🎨 Tonight’s predicted palette — '+p.note;
 renderColourClock();
}
function renderColourClock(){
 const cc=T.colour_clock, box=$('colourclock');
 if(!cc||!cc.phases||!cc.phases.length){box.innerHTML='';return;}
 box.innerHTML='<b>🕰️ Afterglow colour clock</b> <span class="muted">— the evening in phases, not one sunset minute</span>'+
  '<div class="ccstrip" role="img" aria-label="Colour phases tonight: '+
  cc.phases.map(x=>x.label+' '+x.time).join(', ')+'">'+
  cc.phases.map(x=>`<div class="ccphase${x.is_peak_phase?' peak':''}" style="background:${x.hex}" title="${x.time} · ${x.tip}"><b>${x.icon} ${x.label}</b>${x.time}${x.is_peak_phase?'<br>🔥 peak glow':''}</div>`).join('')+'</div>'+
  `<div style="margin-top:6px">${cc.headline}</div>`+
  `<div class="muted">${cc.note}</div>`;
}
async function copyHex(el,hex){
 try{await navigator.clipboard.writeText(hex);
  const old=el.innerHTML; el.innerHTML='<b>✅ Copied</b>'+hex;
  setTimeout(()=>el.innerHTML=old,1400);
 }catch(e){$('paletteNote').textContent='🎨 '+hex+' — copy it manually.';}
}
function kitKey(){return 'ghc-kit-'+T.date}
function packedKit(){try{return JSON.parse(localStorage.getItem(kitKey())||'[]')}catch(e){return[]}}
function renderKit(){
 const kit=T.kit||[], packed=packedKit();
 if(!kit.length){$('kit').innerHTML='<div class="muted">🎒 No kit needed — window version tonight, save the packing for a better sky.</div>';return;}
 const done=kit.filter(k=>packed.includes(k.item)).length;
 $('kit').innerHTML=`<b>🎒 Pack for tonight</b> <span class="muted">— tick as you pack · ${done}/${kit.length}${done===kit.length?' · ready to roll 🚲':''}</span><div class="kitgrid">`+
  kit.map(k=>`<label class="kititem${packed.includes(k.item)?' done':''}"><input type="checkbox" ${packed.includes(k.item)?'checked':''} onchange="toggleKit(this)" data-item="${k.item}"><span>${k.icon} <b>${k.item}</b>${k.essential?' <em>essential</em>':''}<br><span class="muted">${k.why}</span></span></label>`).join('')+'</div>';
}
function toggleKit(cb){
 let p=packedKit();
 p=cb.checked?[...new Set([...p,cb.dataset.item])]:p.filter(x=>x!==cb.dataset.item);
 try{localStorage.setItem(kitKey(),JSON.stringify(p))}catch(e){}
 renderKit();
}

function selectedBudget(){
 const tb=T&&T.time_budget; if(!tb||!tb.options||!tb.options.length)return null;
 return tb.options.find(o=>o.budget_minutes===BUDGET)||
  tb.options.find(o=>o.budget_minutes===tb.recommended_budget)||tb.options[0];
}
function renderBudget(){
 const box=$('budget'), tb=T.time_budget;
 if(!tb||!tb.options||!tb.options.length){box.innerHTML='';return;}
 if(!tb.options.some(o=>o.budget_minutes===BUDGET))BUDGET=tb.recommended_budget;
 const o=selectedBudget();
 box.innerHTML='<b>⏱️ How much time have you got?</b> <span class="muted">— I re-plan the evening around your budget, door to door</span>'+
  '<div class="budgetbtns" role="group" aria-label="Time budget in minutes">'+
  tb.options.map(x=>`<button class="${x.budget_minutes===BUDGET?'on':''}" aria-pressed="${x.budget_minutes===BUDGET}" onclick="BUDGET=${x.budget_minutes};renderBudget()">${x.budget_minutes} min${x.budget_minutes===tb.recommended_budget?' ⭐':''}</button>`).join('')+'</div>'+
  `<div class="budgetdetail" aria-live="polite"><b>${o.headline}</b><br>`+
  `<span class="muted">${o.mode==='window'?'No ride':`Leave ${o.leave_by} · ${o.ride_minutes} min ride to ${o.spot}`} · viewing ${o.viewing_window} (${o.viewing_minutes} min) · back by ${o.back_by} · ${o.total_minutes} min door to door</span></div>`;
}
function renderPeak(){
 const box=$('peakglow'),pg=T.peak_glow;
 if(!pg||!pg.curve){box.innerHTML='';return;}
 const mx=Math.max(...pg.curve.map(c=>c.intensity),1);
 box.innerHTML='<b>🔥 Peak glow minute</b> <span class="muted">— colour is strongest at a minute, not at "sunset"</span>'+
  '<div class="peakbars" role="img" aria-label="Predicted glow intensity every 5 minutes around sunset, peaking at '+pg.peak_time+'">'+
  pg.curve.map(c=>`<i class="${c.time===pg.peak_time?'peak':c.offset_minutes===0?'sunsetbar':''}" style="height:${Math.max(5,100*c.intensity/mx)}%" title="${c.time} · glow ${c.intensity} · low ${c.low}% · mid/high ${c.mid_high}%"></i>`).join('')+'</div>'+
  `<div class="peakscale muted"><span>${pg.curve[0].time}</span><span>☀️ sunset ${T.sunset}</span><span>${pg.curve[pg.curve.length-1].time}</span></div>`+
  `<div style="margin-top:6px">${pg.headline}</div>`+
  `<div class="muted">Why: ${pg.why}. Interpolated from the hourly layers — a prediction, ± a few minutes.</div>`;
}
function render(d,idx){ T=d; if(idx!==undefined)SEL=idx;
 const pt=$('planTitle'); if(pt)pt.innerHTML=(SEL===0?"🗓️ Tonight's plan":
  SEL===1?"🗓️ Tomorrow's plan":'🗓️ '+fmtDay(d.date)+' plan')+
  ' <span class="muted" style="font-size:13px">— the agent\'s call, step by step</span>';
 $('score').innerHTML=T.score+'<small>/100</small>';
 // The ring wears the verdict, like the call-card score: gold only for
 // GO, warm cream for MAYBE, muted lilac for SKIP — a glowing gold ring
 // around a 32 read as a good score the agent had just vetoed.
 const ring=T.score>=60?'#ffd166':T.score>=40?'#ffe9c4':'#c9b3d9';
 $('score').style.color=ring;
 $('score').style.textShadow=T.score>=60?'0 3px 22px rgba(255,160,60,.55)'
  :T.score>=40?'0 3px 18px rgba(255,220,170,.35)':'none';
 $('arc').style.transition='stroke-dashoffset 1.2s, stroke .6s';
 $('arc').style.stroke=ring;
 $('arc').style.strokeDashoffset=490*(1-T.score/100);
 $('verdict').textContent=T.verdict+' · '+T.verdict_zh;
 $('meta').textContent=`Sunset ${T.sunset} · sunrise ${T.sunrise} · fire-cloud chance ${T.fire_cloud} · leave by ${T.leave_by}`;
 $('spot').textContent=`📍 ${T.spot.name} ${T.spot.name_zh} · ${T.spot.ride_minutes} min ride`;
 $('spotwhy').textContent=T.spot.reason?'🤖 Why this spot: '+T.spot.reason:'';
 const so=T.spot_options;
 $('spotrank').innerHTML=so?`<div class="muted">🏁 Spot ranking — ${so.headline}</div>`+
  so.options.map(o=>`<div class="spotrow${o.chosen?' top':''}" title="${o.tradeoff}"><span class="nm">${o.chosen?'⭐':'·'} ${o.name} <span class="muted">${o.ride_minutes} min</span></span><span class="bar"><i style="width:${Math.max(4,Math.min(100,o.fit))}%"></i></span><span>${o.fit}</span></div>`).join('')+
  `<div class="muted">${so.options[1].name}: ${so.options[1].tradeoff}. ${so.switch_if}</div>`:'';
 const rw=T.ride_wind;
 $('ridewind').textContent=rw?`🚲 Ride wind: from ${rw.wind_from} ${rw.wind_from_degrees}° · out ${rw.outbound.kind} ${Math.abs(rw.outbound.along_kmh)} km/h · home ${rw.home.kind} ${Math.abs(rw.home.along_kmh)} km/h${rw.gusts_kmh!=null?' · gusts '+rw.gusts_kmh+' km/h':''}. ${rw.summary}`:'';
 const st=T.storm;
 $('storm').textContent=st?(st.level==='clear'?'⛈️ Storm check: '+st.headline:
  st.headline+' '+st.detail+
  (st.cap_applied?' Sky alone would score '+st.sky_score_before_cap+'/100 — capped at 39.':'')):'';
 $('confidence').textContent=T.confidence?
  `🎯 Confidence ${T.confidence.level} (±${T.confidence.plus_minus}) — ${T.confidence.reason}.`+
  (!VISITOR&&T.date===(WEEK[0]||{}).date?
   ` I re-check myself at ${T.recheck_at}, 60 min before sunset, and refresh the journal.`:''):'';
 // The ride-wind and storm lines above already carry their summary /
 // headline verbatim; advice() repeats them for API readers, so the
 // page drops the echo instead of saying the same thing twice.
 $('advice').innerHTML=(T.advice||[]).filter(a=>
  !(rw&&a.includes(rw.summary))&&
  !(st&&st.level!=='clear'&&a.startsWith(st.headline)))
  .map(a=>`<li>${a}</li>`).join('');
 $('needle').setAttribute('transform',`rotate(${T.compass_degrees} 70 70)`);
 $('compass').textContent=`face ${T.compass_degrees}° ${T.compass} ${T.compass_zh}`;
 if(window._heading!=null)showHeading(window._heading);
 $('window').textContent=`Best window ${T.best_window} · sunset ${T.sunset}`;
 renderPeak();
 renderTwilight();
 if('speechSynthesis' in window)speechSynthesis.cancel();
 const bb=$('briefBtn'); if(bb)bb.textContent='🔊 Hear the briefing';
 $('briefing').innerHTML=T.briefing?`<b>🎙️ ${T.briefing.headline}</b>`+
  `<div style="margin-top:4px">${T.briefing.text}</div>`:'';
 $('plan').innerHTML=(T.plan||[]).map(s=>
  `<li><time>${s.time}</time><span>${s.icon} ${s.text}</span></li>`).join('');
 renderKit();
 renderBudget();
 $('stats').innerHTML=
  stat('☁️ Low / mid / high cloud',`${T.clouds.low}% / ${T.clouds.mid}% / ${T.clouds.high}%`)+
  stat('👀 Visibility',T.visibility_km+' km')+
  stat('🌧️ Rain chance',T.rain_probability+'%')+
  stat('🍃 US AQI',T.us_aqi==null?'—':T.us_aqi+' · '+T.aqi_label)+
  stat('🌡️ Feels like',(T.feels_like_c??'—')+'°C')+
  stat('💨 Wind',T.wind_kmh+' km/h'+(T.ride_wind?' from '+T.ride_wind.wind_from:''));
 const labels={mid_high_cloud:'Mid/high cloud canvas (35)',low_cloud:'Low cloud clear (25)',
  clear_west:'Clear west (20)',visibility:'Visibility (15)',trend:'Trend (5)'};
 const max={mid_high_cloud:35,low_cloud:25,clear_west:20,visibility:15,trend:5};
 $('parts').innerHTML=Object.keys(labels).map(k=>
  `<div>${labels[k]} — <b>${T.score_parts[k]}</b></div>
   <div class="bar"><i style="width:${100*T.score_parts[k]/max[k]}%"></i></div>`).join('');
 const short={mid_high_cloud:'Cloud canvas',low_cloud:'Low cloud clear',
  clear_west:'Clear west',visibility:'Visibility',trend:'Trend'};
 const CD=(window.CALLDAY&&window.CALLDAY.score_parts)?window.CALLDAY:T;
 const weakK=Object.keys(labels).reduce((a,k)=>
  (max[k]-CD.score_parts[k])>(max[a]-CD.score_parts[a])?k:a);
 $('callparts').innerHTML='<div class="cp-head">Where the points went</div>'+
  Object.keys(labels).map(k=>
  `<div class="cprow${k===weakK?' weak':''}"><div class="cp-top"><span>${short[k]}</span>`+
  `<b>${CD.score_parts[k]}/${max[k]}</b></div>`+
  `<div class="cp-bar"><i style="width:${100*CD.score_parts[k]/max[k]}%"></i></div></div>`).join('');
 $('cloudline').innerHTML=(T.hourly_window||[]).map(h=>
  `<div class="cloudhour ${h.is_sunset_hour?'sunset':''}" title="${h.time} low ${h.low}% mid ${h.mid}% high ${h.high}% rain ${h.rain_probability}%">
   <div class="cols"><i style="height:${Math.max(2,h.low)}%;background:#ff7b54"></i><i style="height:${Math.max(2,h.mid)}%;background:#ffd166"></i><i style="height:${Math.max(2,h.high)}%;background:#fff"></i></div>
   <div>${h.is_sunset_hour?'🌇 ':''}${h.time}</div>
   <div class="muted">${h.thunderstorm?'⛈️ thunderstorm':h.rain_probability>=20?'🌧️ '+h.rain_probability+'%':''}</div></div>`).join('');
 const wi=T.what_if||{headline:'',scenarios:[]};
 $('whatifhead').textContent=wi.headline;
 $('whatif').innerHTML=wi.scenarios.map(s=>
  `<li><span>${s.delta>0?'▲':'▼'} If ${s.label}</span>`+
  `<span class="${s.flips?'flip':''}">${T.score} → ${s.score}/100 · ${s.decision}`+
  `${s.flips?' — flips the call':''}</span></li>`).join('');
 const dt=T.decision_trigger;
 $('trigger').innerHTML=dt?`<b>⏰ Recheck trigger — ${dt.recheck_at}</b><div class="muted" style="margin-top:4px">${dt.headline}</div>`:'';
 const mc=T.model_check;
 $('modelcheck').innerHTML=mc?`<b>🧪 Second opinion — independent models</b>`+
  `<div class="muted" style="margin-top:4px">${mc.headline}</div>`+
  (mc.models||[]).map(m=>`<div class="cityrow"><span class="cityname">${m.model}</span>`+
   `<span class="bar"><i style="width:${m.score}%"></i></span>`+
   `<span class="citymeta"><b>${m.score}</b>/100 · ${m.decision} · low ${m.low}% · canvas ${m.mid_high}%</span></div>`).join('')+
  `<div class="muted" style="margin-top:4px">${mc.note}</div>`:'';
 $('week').innerHTML=WEEK.map((w,i)=>
  `<div class="day ${w.date===BEST.date?'best':''} ${w.date===T.date?'sel':''}" role="button" tabindex="0" aria-label="Preview ${w.date}, score ${w.score}" onclick="previewDay(${i})" onkeydown="if(event.key==='Enter'||event.key===' '){event.preventDefault();previewDay(${i})}">${w.date.slice(5)}<b>${w.score}</b>
   🌇 ${w.sunset}${w.storm&&w.storm.veto?' ⛈️':''}${w.fog_frost&&w.fog_frost.level==='high'?' 🌫️':''}${w.ground&&w.ground.state==='puddles'?' 💧':''}${w.meteor&&w.meteor.level==='promising'?' ☄️':''}${w.aurora&&w.aurora.level==='promising'?' 🌌':''}${w.iss&&w.iss.level==='promising'?' 🛰️':''}${w.snow&&['falling','cover'].includes(w.snow.state)?' ❄️':''}${w.barometer&&w.barometer.trend==='falling_fast'?' 📉':''}${w.barometer&&w.barometer.trend==='rising_fast'?' 📈':''}${w.uv&&w.uv.level==='high'?' 🧴':''}${w.thermal&&w.thermal.level==='high'?(w.thermal.kind==='cold'?' 🥶':' 🔥'):''}${w.optical&&w.optical.level==='promising'?' 🎀':''}${w.sun_disc&&w.sun_disc.level==='promising'?' 🟢':''}${w.planets&&w.planets.level==='promising'?' 🪐':''}${w.dark_sky&&w.dark_sky.level==='promising'?' 🔭':''}${w.moonrise&&w.moonrise.level==='golden'?' 🌕':''}${w.cloud_drift&&w.cloud_drift.level==='fast'?' 🌀':''}${w.lens_dew&&w.lens_dew.level==='high'?' 🧽':''}${w.smoke_haze&&['smoky','thick'].includes(w.smoke_haze.level)?' 🟠':''}${w.mirror&&w.mirror.level==='promising'?' 🪞':''}${w.first_stars&&w.first_stars.level==='promising'?' ⭐':''}<br><span class="muted">${w.storm&&w.storm.veto?'storm veto':w.verdict}</span></div>`).join('');
 $('phototips').innerHTML=(T.photo_tips||[]).map(t=>`<li>${t}</li>`).join('');
 const cam=T.camera;
 $('camera').innerHTML=cam?`<b>📷 Camera coach — settings for tonight's light</b>`+
  `<div class="muted" style="margin-top:4px">${cam.headline}</div>`+
  cam.rows.map(r=>`<div class="camrow"><span>${r.shot} <span class="muted">${r.time}</span></span>`+
   `<span><span class="set">${r.settings.text}</span> <span class="muted">· phone: ${r.phone} — ${r.why}</span></span></div>`).join('')+
  `<div class="muted" style="margin-top:6px">How I got these: ${cam.method}</div>`+
  (T.long_exposure?`<div style="margin-top:10px"><b>🎞️ Long exposure &amp; ND — stretch the light</b></div>`+
   `<div class="muted" style="margin-top:4px">${T.long_exposure.headline}</div>`+
   T.long_exposure.rows.map(r=>`<div class="camrow"><span>${r.label} <span class="muted">${r.target_seconds}s</span></span>`+
    `<span><span class="set">${r.recipe}</span> <span class="muted">· ${r.use}</span></span></div>`).join('')+
   `<div class="muted" style="margin-top:6px">${T.long_exposure.phone}. How I got these: ${T.long_exposure.method}</div>`:''):'';
 const sh=T.shadow;
 $('shadow').innerHTML=sh?`<b>👤 Shadow &amp; portrait light — where to stand</b>`+
  `<div class="muted" style="margin-top:4px">${sh.headline}</div>`+
  (sh.rows||[]).map(r=>`<div class="camrow"><span>${r.label} <span class="muted">${r.time}</span></span>`+
   `<span><span class="set">shadow ≈${r.shadow_multiple>25?'>25':r.shadow_multiple}× height → ${r.shadow_degrees}° ${r.shadow_compass}</span> <span class="muted">· sun ${r.sun_altitude_deg}° up</span></span></div>`).join('')+
  (sh.setups||[]).map(s=>`<div class="camrow"><span>${s.icon} ${s.name}</span>`+
   `<span><span class="set">camera faces ${s.camera_degrees}° ${s.camera_compass}</span> <span class="muted">· ${s.how}</span></span></div>`).join('')+
  `<div class="muted" style="margin-top:6px">How I got these: ${sh.method}</div>`:'';
 const rb=T.rainbow;
 $('rainbow').innerHTML=rb?`<b>🌈 Turn-around check — ${rb.chance_pct}% rainbow chance (${rb.level})</b>`+
  `<div class="bar"><i style="width:${Math.max(2,rb.chance_pct)}%"></i></div>`+
  `<div>${rb.headline}. ${rb.detail}</div>`+
  `<div class="muted" style="margin-top:4px">${rb.instruction} Check ${rb.check_window}. `+
  `How I got ${rb.chance_pct}%: ${rb.method}.</div>`:'';
 const cg=T.contingency;
 $('contingency').innerHTML=cg?`<b>🛟 Plan A / B / C — decided before the sky does</b>`+
  `<div class="muted" style="margin-top:4px">${cg.headline}</div>`+
  cg.branches.map(b=>`<div class="branch"><span class="tag">${b.icon} ${b.label}</span>`+
   `<span><span class="cond">If ${b.condition.charAt(0).toLowerCase()+b.condition.slice(1)}:</span> ${b.action}</span></div>`).join(''):'';
 const gl=T.glare;
 $('glare').innerHTML=gl?`<b>🕶️ Low-sun glare — the ride out, planned too</b>`+
  `<div style="margin-top:4px">${gl.headline}</div>`+
  (gl.actions&&gl.actions.length?`<ul>`+gl.actions.map(a=>`<li>${a.icon} ${a.text}</li>`).join('')+`</ul>`:'')+
  (gl.note?`<div class="muted" style="margin-top:6px">${gl.note}</div>`:''):'';
 const rh=T.ride_home;
 $('ridehome').innerHTML=rh?`<b>🏡 Ride home — the dark leg, planned too</b>`+
  `<div style="margin-top:4px">${rh.headline}</div>`+
  (rh.checks&&rh.checks.length?`<ul>`+rh.checks.map(c=>`<li>${c.icon} ${c.text}</li>`).join('')+`</ul>`:'')+
  (rh.note?`<div class="muted" style="margin-top:6px">${rh.note}</div>`:''):'';
 const ff=T.fog_frost;
 $('fogfrost').innerHTML=ff?`<b>🌫️ Fog &amp; frost watch — the clear-sky trap after dark</b>`+
  `<div style="margin-top:4px">${ff.headline}</div>`+
  `<div class="muted" style="margin-top:4px">${ff.detail}</div>`+
  (ff.actions&&ff.actions.length?`<ul>`+ff.actions.map(a=>`<li>${a.icon} ${a.text}</li>`).join('')+`</ul>`:'')+
  `<div class="muted" style="margin-top:6px">How I judge it: ${ff.method}.</div>`:'';
 const gr=T.ground;
 $('ground').innerHTML=gr?`<b>💧 Ground watch — today's rain, tonight's mirror</b>`+
  `<div style="margin-top:4px">${gr.headline}</div>`+
  `<div class="muted" style="margin-top:4px">${gr.detail}</div>`+
  (gr.actions&&gr.actions.length?`<ul>`+gr.actions.map(a=>`<li>${a.icon} ${a.text}</li>`).join('')+`</ul>`:'')+
  `<div class="muted" style="margin-top:6px">How I judge it: ${gr.method}.</div>`:'';
 const sn=T.snow;
 $('snow').innerHTML=sn?`<b>❄️ Snow &amp; ice watch — white foreground, slippery road</b>`+
  `<div style="margin-top:4px">${sn.headline}</div>`+
  `<div class="muted" style="margin-top:4px">${sn.detail}</div>`+
  (sn.actions&&sn.actions.length?`<ul>`+sn.actions.map(a=>`<li>${a.icon} ${a.text}</li>`).join('')+`</ul>`:'')+
  `<div class="muted" style="margin-top:6px">How I judge it: ${sn.method}.</div>`:'';
 const ba=T.barometer;
 $('barometer').innerHTML=ba?`<b>🧭 Barometer — is tonight's sky arriving or leaving?</b>`+
  `<div style="margin-top:4px">${ba.headline}</div>`+
  (ba.points&&ba.points.length>2?(()=>{const hs=ba.points.map(p=>p.hpa),lo=Math.min(...hs),hi=Math.max(...hs),rg=Math.max(1,hi-lo);
    return `<div class="barospark" role="img" aria-label="Pressure ${ba.pressure_hpa} hPa at sunset, tendency ${ba.tendency_hpa_per_3h} hPa per 3 hours">`+
    ba.points.map(p=>`<i class="${p.offset_hours===0?'now':''}" style="height:${Math.round(15+85*(p.hpa-lo)/rg)}%" title="${p.time} · ${p.hpa} hPa"></i>`).join('')+`</div>`+
    `<div class="muted" style="display:flex;justify-content:space-between"><span>${ba.points[0].time} · ${ba.points[0].hpa} hPa</span><span>sunset ${ba.pressure_hpa} hPa</span><span>${ba.points[ba.points.length-1].time} · ${ba.points[ba.points.length-1].hpa} hPa</span></div>`;})():'')+
  `<div class="muted" style="margin-top:4px">${ba.detail}</div>`+
  (ba.actions&&ba.actions.length?`<ul>`+ba.actions.map(a=>`<li>${a.icon} ${a.text}</li>`).join('')+`</ul>`:'')+
  `<div class="muted" style="margin-top:6px">How I judge it: ${ba.method}.</div>`:''; 
 const uv=T.uv;
 $('uv').innerHTML=uv?`<b>🧴 Sun-safety — UV on the ride out</b>`+
  `<div style="margin-top:4px">${uv.headline}</div>`+
  (uv.points&&uv.points.length>2?(()=>{const hi=Math.max(3,...uv.points.map(p=>p.uv));
    return `<div class="barospark" role="img" aria-label="UV index ${uv.leave_uv} at leave-by, day peak ${uv.peak_uv} at ${uv.peak_time}">`+
    uv.points.map(p=>`<i class="${p.is_leave_hour?'now':''}" style="height:${Math.round(8+92*p.uv/hi)}%" title="${p.time} · UV ${p.uv}"></i>`).join('')+`</div>`+
    `<div class="muted" style="display:flex;justify-content:space-between"><span>${uv.points[0].time} · UV ${uv.points[0].uv}</span><span>leave-by UV ${uv.leave_uv}</span><span>sunset UV ${uv.sunset_uv}</span></div>`;})():'')+
  `<div class="muted" style="margin-top:4px">${uv.detail}</div>`+
  (uv.actions&&uv.actions.length?`<ul>`+uv.actions.map(a=>`<li>${a.icon} ${a.text}</li>`).join('')+`</ul>`:'')+
  `<div class="muted" style="margin-top:6px">How I judge it: ${uv.method}.</div>`:'';
 const th=T.thermal;
 $('thermal').innerHTML=th?`<b>🌡️ Thermal coach — heat out, wind chill home</b>`+
  `<div style="margin-top:4px">${th.headline}</div>`+
  (th.points&&th.points.length>2?(()=>{const vals=th.points.map(p=>p.feels_c);const lo=Math.min(...vals),hi=Math.max(...vals),rg=Math.max(1,hi-lo);
    return `<div class="barospark" role="img" aria-label="Feels-like temperature around sunset, ${lo} to ${hi} degrees">`+
    th.points.map(p=>`<i class="${p.is_leave_hour?'now':''}" style="height:${Math.round(15+85*(p.feels_c-lo)/rg)}%" title="${p.time} · feels ${p.feels_c}°C"></i>`).join('')+`</div>`+
    `<div class="muted" style="display:flex;justify-content:space-between"><span>${th.points[0].time} · feels ${th.points[0].feels_c}°C</span><span>shade-WBGT ${th.wbgt_shade_c}°C${th.wind_chill_c!=null?' · wind chill '+th.wind_chill_c+'°C':''}</span><span>${th.points[th.points.length-1].time} · feels ${th.points[th.points.length-1].feels_c}°C</span></div>`;})():'')+
  `<div class="muted" style="margin-top:4px">${th.detail}</div>`+
  (th.actions&&th.actions.length?`<ul>`+th.actions.map(a=>`<li>${a.icon} ${a.text}</li>`).join('')+`</ul>`:'')+
  `<div class="muted" style="margin-top:6px">How I judge it: ${th.method}.</div>`:'';
 const dl=T.daylight;
 $('daylight').innerHTML=dl?`<b>☀️ Daylight &amp; season — where the evenings are heading</b>`+
  `<div style="margin-top:4px">${dl.headline}</div>`+
  `<div class="muted" style="margin-top:4px">${dl.detail}</div>`+
  (dl.actions&&dl.actions.length?`<ul>`+dl.actions.map(a=>`<li>${a.icon} ${a.text}</li>`).join('')+`</ul>`:'')+
  `<div class="muted" style="margin-top:6px">How I judge it: ${dl.method}.</div>`:'';
 const op=T.optical;
 $('optical').innerHTML=op?`<b>🎀 Optical watch — the other sky</b>`+
  `<div style="margin-top:4px">${op.headline}</div>`+
  (op.phenomena&&op.phenomena.length?`<ul>`+op.phenomena.map(p=>`<li>${p.icon} <b>${p.name}</b> ≈${p.chance_pct}% · ${p.window} · face ${p.look_degrees}° ${p.look_compass} — ${p.note}</li>`).join('')+`</ul>`:'')+
  `<div class="muted" style="margin-top:4px">${op.detail}</div>`+
  (op.actions&&op.actions.length?`<ul>`+op.actions.map(a=>`<li>${a.icon} ${a.text}</li>`).join('')+`</ul>`:'')+
  `<div class="muted" style="margin-top:6px">How I judge it: ${op.method}.</div>`:'';
 const sd=T.sun_disc;
 $('sundisc').innerHTML=sd?`<b>🟢 Sun disc — contact times & the green flash</b>`+
  `<div style="margin-top:4px">${sd.headline}</div>`+
  (sd.contacts&&sd.contacts.length?`<ul>`+sd.contacts.map(c=>`<li>${c.icon} <b>${c.time}</b> ${c.label} — ${c.note}</li>`).join('')+`</ul>`:'')+
  `<div class="muted" style="margin-top:4px">${sd.detail}</div>`+
  (sd.actions&&sd.actions.length?`<ul>`+sd.actions.map(a=>`<li>${a.icon} ${a.text}</li>`).join('')+`</ul>`:'')+
  `<div class="muted" style="margin-top:6px">How I judge it: ${sd.method}.</div>`:''; 
 const pl=T.planets;
 $('planets').innerHTML=pl?`<b>🪐 Planet watch — who owns the sky after dark</b>`+
  `<div style="margin-top:4px">${pl.headline}</div>`+
  (pl.planets&&pl.planets.length?`<ul>`+pl.planets.map(x=>`<li>${x.icon} <b>${x.name}</b> — ${x.note} <span class="muted">(${x.look})</span></li>`).join('')+`</ul>`:'')+
  `<div class="muted" style="margin-top:4px">${pl.detail}</div>`+
  (pl.actions&&pl.actions.length?`<ul>`+pl.actions.map(a=>`<li>${a.icon} ${a.text}</li>`).join('')+`</ul>`:'')+
  `<div class="muted" style="margin-top:6px">How I judge it: ${pl.method}.</div>`:''; 
 const dk=T.dark_sky;
 $('darksky').innerHTML=dk?`<b>🔭 Dark-sky coach — after true night</b>`+
  `<div style="margin-top:4px">${dk.headline}</div>`+
  `<div class="muted" style="margin-top:4px">${dk.detail}</div>`+
  (dk.actions&&dk.actions.length?`<ul>`+dk.actions.map(a=>`<li>${a.icon} ${a.text}</li>`).join('')+`</ul>`:'')+
  `<div class="muted" style="margin-top:6px">How I judge it: ${dk.method}.</div>`:'';
 const mr=T.moonrise;
 $('moonrise').innerHTML=mr?`<b>🌕 Moonrise coach — the second golden hour</b>`+
  `<div style="margin-top:4px">${mr.headline}</div>`+
  `<div class="muted" style="margin-top:4px">${mr.detail}</div>`+
  (mr.actions&&mr.actions.length?`<ul>`+mr.actions.map(a=>`<li>${a.icon} ${a.text}</li>`).join('')+`</ul>`:'')+
  `<div class="muted" style="margin-top:6px">How I judge it: ${mr.method}.</div>`:'';
 const cd=T.compass_declination;
 $('declination').innerHTML=cd?`<b>🧭 Compass correction — true vs magnetic north</b>`+
  `<div style="margin-top:4px">${cd.headline}</div>`+
  `<div class="muted" style="margin-top:4px">${cd.detail}</div>`+
  (cd.actions&&cd.actions.length?`<ul>`+cd.actions.map(a=>`<li>${a.icon} ${a.text}</li>`).join('')+`</ul>`:'')+
  `<div class="muted" style="margin-top:6px">How I judge it: ${cd.method}.</div>`:'';
 const hz=T.horizon;
 $('horizon').innerHTML=hz?`<b>🏙️ Horizon coach — your skyline, not the textbook horizon</b>`+
  `<div style="margin-top:4px">${hz.headline}</div>`+
  (hz.rows&&hz.rows.length?`<div style="margin-top:10px"><label for="horizonSlider">Your skyline toward ${T.compass_degrees}° ${T.compass}: <b id="horizonDeg"></b></label><br>`+
   `<input id="horizonSlider" type="range" min="0" max="10" step="1" style="width:100%;max-width:420px" oninput="horizonPick(this.value)" aria-label="Skyline height in degrees">`+
   `<div id="horizonPick" style="margin-top:4px"></div></div>`:'')+
  `<div class="muted" style="margin-top:4px">${hz.detail}</div>`+
  (hz.actions&&hz.actions.length?`<ul>`+hz.actions.map(a=>`<li>${a.icon} ${a.text}</li>`).join('')+`</ul>`:'')+
  `<div class="muted" style="margin-top:6px">How I judge it: ${hz.method}.</div>`:'';
 if(hz&&hz.rows&&hz.rows.length){let v=3;try{v=Math.min(10,Math.max(0,parseInt(localStorage.getItem('ghc-horizon-deg')||'3',10)||0));}catch(e){}
  const sl=$('horizonSlider'); if(sl){sl.value=v; horizonPick(v,true);}}
 const dr=T.cloud_drift;
 $('clouddrift').innerHTML=dr?`<b>🌀 Cloud traffic — where tonight's canvas is heading</b>`+
  `<div style="margin-top:4px">${dr.headline}</div>`+
  `<div class="muted" style="margin-top:4px">${dr.detail}</div>`+
  (dr.actions&&dr.actions.length?`<ul>`+dr.actions.map(a=>`<li>${a.icon} ${a.text}</li>`).join('')+`</ul>`:'')+
  `<div class="muted" style="margin-top:6px">How I judge it: ${dr.method}.</div>`:'';
 const dw=T.lens_dew;
 $('lensdew').innerHTML=dw?`<b>💧 Lens-dew coach — the fog on your glass</b>`+
  `<div style="margin-top:4px">${dw.headline}</div>`+
  `<div class="muted" style="margin-top:4px">${dw.detail}</div>`+
  (dw.actions&&dw.actions.length?`<ul>`+dw.actions.map(a=>`<li>${a.icon} ${a.text}</li>`).join('')+`</ul>`:'')+
  `<div class="muted" style="margin-top:6px">How I judge it: ${dw.method}.</div>`:'';
 const sm=T.smoke_haze;
 $('smokehaze').innerHTML=sm?`<b>🟠 Smoke & dust haze — the air is a filter</b>`+
  `<div style="margin-top:4px">${sm.headline}</div>`+
  `<div class="muted" style="margin-top:4px">${sm.detail}</div>`+
  (sm.actions&&sm.actions.length?`<ul>`+sm.actions.map(a=>`<li>${a.icon} ${a.text}</li>`).join('')+`</ul>`:'')+
  `<div class="muted" style="margin-top:6px">How I judge it: ${sm.method}.</div>`:'';
 const mw=T.mirror;
 $('mirror').innerHTML=mw?`<b>🪞 Mirror water — will the lake double the sky?</b>`+
  `<div style="margin-top:4px">${mw.headline}</div>`+
  `<div class="muted" style="margin-top:4px">${mw.detail}</div>`+
  (mw.actions&&mw.actions.length?`<ul>`+mw.actions.map(a=>`<li>${a.icon} ${a.text}</li>`).join('')+`</ul>`:'')+
  `<div class="muted" style="margin-top:6px">How I judge it: ${mw.method}.</div>`:'';
 const au=T.aurora;
 $('aurora').innerHTML=au?`<b>🌌 Aurora watch — space weather after dark</b>`+
  `<div style="margin-top:4px">${au.headline}</div>`+
  `<div class="muted" style="margin-top:4px">${au.detail}</div>`+
  (au.actions&&au.actions.length?`<ul>`+au.actions.map(a=>`<li>${a.icon} ${a.text}</li>`).join('')+`</ul>`:'')+
  `<div class="muted" style="margin-top:6px">How I judge it: ${au.method}.</div>`:'';
 const is=T.iss;
 $('iss').innerHTML=is?`<b>🛰️ ISS watch — a man-made star after dark</b>`+
  `<div style="margin-top:4px">${is.headline}</div>`+
  `<div class="muted" style="margin-top:4px">${is.detail}</div>`+
  (is.actions&&is.actions.length?`<ul>`+is.actions.map(a=>`<li>${a.icon} ${a.text}</li>`).join('')+`</ul>`:'')+
  `<div class="muted" style="margin-top:6px">How I judge it: ${is.method}.</div>`:'';
 const fs=T.first_stars;
 $('firststars').innerHTML=fs?`<b>⭐ First stars — who punches through the afterglow first?</b>`+
  `<div style="margin-top:4px">${fs.headline}</div>`+
  (fs.stars&&fs.stars.length?`<div class="muted" style="margin-top:4px">`+fs.stars.map(x=>`${x.name} ~${x.appears_at} · ${x.altitude_deg}° up · ${x.azimuth_deg}° ${x.compass}`).join(' &nbsp;·&nbsp; ')+`</div>`:'')+
  `<div class="muted" style="margin-top:4px">${fs.detail}</div>`+
  (fs.actions&&fs.actions.length?`<ul>`+fs.actions.map(a=>`<li>${a.icon} ${a.text}</li>`).join('')+`</ul>`:'')+
  `<div class="muted" style="margin-top:6px">How I judge it: ${fs.method}.</div>`:'';
 const me=T.meteor;
 $('meteor').innerHTML=me?`<b>☄️ Meteor watch — after the afterglow</b>`+
  `<div style="margin-top:4px">${me.headline}</div>`+
  `<div class="muted" style="margin-top:4px">${me.detail}</div>`+
  (me.actions&&me.actions.length?`<ul>`+me.actions.map(a=>`<li>${a.icon} ${a.text}</li>`).join('')+`</ul>`:'')+
  `<div class="muted" style="margin-top:6px">How I judge it: ${me.method}.</div>`:'';
 renderReminder();
 renderRating();
 $('phrase').textContent=T.phrase.en;
 renderQuiz();
 renderSky();
 tick();
}
function renderEvolution(evo){
 const box=$('evolution');
 if(!evo||!evo.checkpoints||!evo.checkpoints.length){box.style.display='none';box.innerHTML='';return;}
 box.style.display='';
 const points=evo.checkpoints.map((p,i)=>
  (i?'<span class="evo-arrow">→</span>':'')+
  `<span class="evo-point" title="${p.source}">${p.time} · <b>${p.score}/100</b> · ${p.decision}</span>`
 ).join('');
 box.innerHTML='<b class="nb-label">Forecast evolution</b> <span class="muted">— how today’s sky has moved since I first logged it</span>'+
  `<div class="evo-track">${points}</div><div class="muted" style="margin-top:7px"></div>`;
 box.lastElementChild.textContent=evo.summary;
}
function renderWeekPlan(wp){
 const card=$('weekplancard');
 if(!wp||!wp.ranked||!wp.ranked.length){card.style.display='none';return;}
 card.style.display='block';
 $('weekPlanHeadline').textContent='🤖 '+wp.headline;
 $('weekPlanDetail').textContent=wp.detail||'';
 const tag=r=>wp.primary&&r.date===wp.primary.date?' ⭐ primary':
  wp.backup&&r.date===wp.backup.date?' 🛟 backup':'';
 $('weekPlanRanked').innerHTML=wp.ranked.slice(0,3).map(r=>
  `<div class="cityrow${r.rank===1?' best':''}"><span class="cityname">#${r.rank} ${r.weekday} ${r.date.slice(5)}${r.is_weekend?' 🎉':''}</span>`+
  `<span class="bar"><i style="width:${r.risk_adjusted}%"></i></span>`+
  `<span class="citymeta"><b>${r.score}</b>/100 · adj ${r.risk_adjusted} · ${r.decision}${tag(r)}</span></div>`).join('');
 $('weekPlanMethod').textContent='How I chose: '+wp.method+
  `. ${wp.go_evenings} GO evening${wp.go_evenings===1?'':'s'} this week — strategy: ${wp.strategy}.`;
}
function saveSnapshot(j){
 // Last-good forecast, kept in this browser only so the plan survives
 // a dead connection at the viewing spot. The payload carries no
 // coordinates (label + timezone only), and neither does this snapshot.
 try{localStorage.setItem('ghc-last-forecast-v1',JSON.stringify(
  {saved_at:Date.now(),label:j.location?j.location.label:'',
   timezone:j.location?j.location.timezone:'',j}))}catch(e){}
}
function readSnapshot(){
 try{
  const s=JSON.parse(localStorage.getItem('ghc-last-forecast-v1')||'null');
  if(!s||!s.j||!s.j.today||Date.now()-s.saved_at>36*3600*1000)return null;
  const q=new URLSearchParams(LOC.replace(/^\?/,''));
  const wantLabel=q.get('label'),wantTz=q.get('tz');
  // Never show another place's sky: the snapshot must match the place
  // currently asked for (home snapshot only for the home view).
  if(wantLabel&&s.label!==wantLabel)return null;
  if(wantTz&&s.timezone!==wantTz)return null;
  if(!wantLabel&&s.j.location&&s.j.location.mode!=='home')return null;
  return s;
 }catch(e){return null}
}
function staleAge(ms){const m=Math.max(1,Math.round(ms/60000));
 return m<60?m+' min':Math.floor(m/60)+'h '+(m%60)+'m'}
async function load(){
 $('callcard').classList.add('loading');
 $('callcard').classList.remove('nodata');
 $('locstatus').textContent='Loading…';
 try{
  const j=await (await fetch('/api/today'+LOC,{signal:AbortSignal.timeout?AbortSignal.timeout(12000):undefined})).json();
  if(j.error) throw new Error(j.error);
  saveSnapshot(j);
  applyData(j,null);
 }catch(e){
  hist(); // resolve the Box proof strip even when the sky fetch fails
  const s=readSnapshot();
  if(s){applyData(s.j,s);return;}
  $('callcard').classList.remove('loading');
  $('callcard').classList.add('nodata');
  $('locstatus').textContent='';
  $('decision').textContent='—';$('decision').className='pill skip';
  $('callscore').className='callscore skip';
  $('callmarker').style.opacity='0';
  $('tl-now').textContent='unreachable right now';
  $('callwhereText').textContent='The viewing spot picks itself once the sky loads — or try your own location.';
  $('callhead').textContent="Tonight's sky is unreachable right now";
  $('calldetail').innerHTML='No saved forecast on this device either — the agent retries automatically when you are back online.'+
   '<button class="retrybtn" onclick="load()">Retry now</button>';
  $('verdict').textContent='⚠️ Weather data is taking a break';
  $('meta').innerHTML='The agent will retry automatically when you are back online. <button onclick="load()">Retry now</button>';
 }
}
window.addEventListener('online',()=>load());
// Tonight on one line (see .calltl): all times come from fields the day
// already computed. The *_iso fields carry the place's own UTC offset,
// so they parse to absolute instants and the "now" dot stays honest for
// a visitor on another continent.
let CALLTL=null;
function tlMs(iso){return Date.parse(iso)}
function fmtDur(ms){const m=Math.max(0,Math.round(ms/60000));
 return m<60?m+'m':Math.floor(m/60)+'h '+(m%60?String(m%60).padStart(2,'0')+'m':'')}
function renderCallTimeline(t,decision,tz){
 const track=$('tl-track');if(!track)return;
 const leave=tlMs(t.leave_iso),bs=tlMs(t.best_start_iso),
  be=tlMs(t.best_end_iso),ss=tlMs(t.sunset_iso);
 const peak=(t.peak_glow&&typeof t.peak_glow.offset_minutes==='number')
  ?ss+t.peak_glow.offset_minutes*60000:null;
 const skip=decision==='SKIP';
 const start=skip?bs-20*60000:Math.min(leave,bs),end=be+8*60000;
 if(!(end>start)){track.innerHTML='';CALLTL=null;return}
 const pct=x=>Math.max(0,Math.min(100,(x-start)/(end-start)*100));
 const hm=x=>t.best_window.split('–')[x];
 let h=`<div class="tl-dim l" style="width:${pct(bs)}%"></div>`+
  `<div class="tl-dim r" style="width:${100-pct(be)}%"></div>`+
  `<div class="tl-band${skip?' muted':''}" style="left:${pct(bs)}%;width:${pct(be)-pct(bs)}%"></div>`;
 const labels=skip
  ?[[bs,'Opens',hm(0),'first'],[ss,'Sunset',t.sunset,''],[be,'Ends',hm(1),'last']]
  :[[leave,'Leave',t.leave_by,'first'],[bs,'Opens',hm(0),''],
    [ss,'Sunset',t.sunset,''],[be,'Ends',hm(1),'last']];
 labels.forEach(L=>{h+=`<div class="tl-tick" style="left:${pct(L[0])}%"></div>`+
  `<div class="tl-label ${L[3]}" style="left:${pct(L[0])}%">${L[1]}<b>${L[2]}</b></div>`});
 if(peak!==null)h+=`<div class="tl-peak${skip?' muted':''}" style="left:${pct(peak)}%"></div>`+
  `<div class="tl-peaklabel${skip?' muted':''}" style="left:${Math.max(9,Math.min(91,pct(peak)))}%">◆ peak ${t.peak_glow.peak_time}</div>`;
 h+='<div class="tl-now" id="tl-dot"></div>';
 track.innerHTML=h;
 $('calltl').setAttribute('aria-label','Tonight timeline: '+
  labels.map(L=>L[1]+' '+L[2]).join(', ')+
  (peak!==null?', peak glow '+t.peak_glow.peak_time:''));
 CALLTL={start,end,leave,bs,be,ss,skip};
 updateCallTimelineNow();
}
function updateCallTimelineNow(){
 if(!CALLTL)return;
 const now=Date.now(),dot=$('tl-dot'),head=$('tl-now');
 if(dot){dot.style.left=Math.max(0,Math.min(100,
  (now-CALLTL.start)/(CALLTL.end-CALLTL.start)*100))+'%';
  dot.style.opacity=(now>=CALLTL.start&&now<=CALLTL.end)?'1':'0'}
 if(!head)return;
 head.textContent=
  now<CALLTL.leave&&!CALLTL.skip?'Leave in '+fmtDur(CALLTL.leave-now):
  now<CALLTL.bs?(CALLTL.skip?'Window opens in ':'Best window in ')+fmtDur(CALLTL.bs-now):
  now<=CALLTL.be?'Best window now — '+fmtDur(CALLTL.be-now)+' left':
  "Tonight's window has passed";
}
async function previewDay(i){
 // Week entries arrive as summaries; the full day loads on first tap
 // and is cached in place, so repeat taps stay instant and offline.
 // Summaries carry a provisional spot too, so spot alone no longer
 // proves a full day — advice only exists on the full payload, and
 // rendering a summary crashed mid-render after tonight's window.
 if(WEEK[i]&&WEEK[i].advice){render(WEEK[i],i);return}
 try{
  const j=await (await fetch('/api/today'+(LOC?LOC+'&':'?')+'day='+i)).json();
  if(j.error||!j.day)throw new Error(j.error||'no day');
  WEEK[i]=j.day; render(WEEK[i],i);
 }catch(e){
  $('locstatus').textContent="That day's detail needs a connection — tonight's saved plan still works offline.";
 }
}
function fmtDay(iso){const d=new Date(iso+'T12:00:00Z');
 return isNaN(d)?iso.slice(5):d.toLocaleDateString('en-GB',
 {weekday:'short',day:'numeric',month:'short',timeZone:'UTC'});}
function applyData(j,stale){
  WEEK=j.week; BEST=j.best_day; VISITOR=j.location&&j.location.mode==='visitor';
  if(j.agent_call){const c=j.agent_call;
   $('callcard').classList.remove('loading');
   $('callcard').style.display='grid';
   // Once tonight's best window ends, a judge landing here should not
   // meet a stale "drop everything" for an evening already gone: the
   // card rolls to tomorrow's call (same fields, week[1]) and says so.
   const tm=(j.week&&j.week[1]&&Date.now()>Date.parse(j.today.best_end_iso))?j.week[1]:null;
   const t=tm||j.today; window.CALLDAY=t;
   const dec=tm?(t.score>=60?'GO':t.score>=40?'MAYBE':'SKIP'):c.decision;
   $('tl-title').textContent=tm?'Tomorrow, on one line':'Tonight, on one line';
   const nt=$('navtonight'); if(nt)nt.textContent=tm?'Tomorrow':'Tonight';
   $('calllabel').textContent=tm?"Tonight's window has passed — tomorrow's call":"The agent's call for today";
   $('decision').textContent=dec;
   $('decision').className='pill'+(dec==='MAYBE'?' maybe':dec==='SKIP'?' skip':'');
   $('callhead').textContent=tm?(dec==='GO'?'Tomorrow is worth planning around.':dec==='MAYBE'?'Tomorrow: only if you are already out.':'Tomorrow looks like a save-the-ride evening.'):c.headline;
   $('calldetail').textContent=tm?('Tonight closed at '+j.today.score+'/100; its window ended '+j.today.best_window.split('–')[1]+'. Tomorrow scores '+t.score+'/100 — '+t.verdict+', sunset '+t.sunset+', face '+t.compass_degrees+'° '+t.compass+'.'):c.detail;
   $('callscore').className='callscore'+(dec==='MAYBE'?' maybe':dec==='SKIP'?' skip':'');
   $('callscore').innerHTML=t.score+'<small>/100</small>';
   const cm=$('callmarker');cm.style.left=Math.max(0,Math.min(100,t.score))+'%';cm.style.opacity='1';
   $('calldate').textContent=fmtDay(t.date)+' · '+t.verdict;
   $('callplace').textContent=j.location?(j.location.label+(j.location.timezone?' · '+j.location.timezone.replace(/_/g,' '):'')):'Demo location';
   const face=t.compass_degrees+'° '+t.compass;
   const bi2=c.better_day?(j.week||[]).findIndex(d=>d.date===c.better_day.date):-1;
   const facts=(!tm&&dec==='SKIP'&&c.better_day)?
    [['Sunset',t.sunset],['Face',face],
     ['Better bet ›',fmtDay(c.better_day.date)+' · '+c.better_day.score+'/100',bi2],
     ['Leave '+fmtDay(c.better_day.date).split(' ')[0],c.better_day.leave_by]]:
    [['Sunset',t.sunset],['Leave by',t.leave_by],['Face',face],
     ['Best window',t.best_window]];
   const dial=`<svg class="facedial" viewBox="0 0 30 30" aria-hidden="true">`+
    `<circle cx="15" cy="15" r="13.5" fill="rgba(0,0,0,.28)" stroke="rgba(255,255,255,.42)"/>`+
    `<text x="15" y="8.5" fill="rgba(255,255,255,.85)" font-size="6.5" font-weight="700" text-anchor="middle">N</text>`+
    `<g transform="rotate(${t.compass_degrees} 15 15)"><polygon points="15,5 18.2,16 11.8,16" fill="#ffd166"/>`+
    `<polygon points="15,25 18.2,16 11.8,16" fill="rgba(255,255,255,.4)"/></g>`+
    `<circle cx="15" cy="15" r="2" fill="#fff"/></svg>`;
   $('callfacts').innerHTML=facts.map(f=>
    `<div class="callfact${f[0]==='Face'?' face':''}${f[2]>=0?' tap':''}"${f[2]>=0?` role="button" tabindex="0" data-day="${f[2]}" aria-label="Preview the better evening, ${f[1]}"`:''}><span>${f[0]}</span><b>${f[1]}</b>${f[0]==='Face'?dial:''}</div>`).join('');
   document.querySelectorAll('#callfacts .tap').forEach(el=>{
    const go=()=>{previewDay(+el.dataset.day);
     document.getElementById('plancard').scrollIntoView({behavior:'smooth',block:'start'})};
    el.onclick=go;
    el.onkeydown=e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();go()}}});
   const cw=$('callwhereText');
   if(cw)cw.innerHTML=tm?(t.spot?
     (dec==='SKIP'?'If passing tomorrow: ':'Provisional spot: ')+
     '<b></b> · <span style="white-space:nowrap">'+t.spot.ride_minutes+
     ' min ride</span> — re-picked at tomorrow’s <b>12:30</b> check':
     'Spot is re-picked at the <b>12:30</b> check'):
    (dec==='SKIP'?'If passing: ':'Head to ')+'<b></b> · <span style="white-space:nowrap">'+t.spot.ride_minutes+' min ride</span>';
   if(cw&&t.spot)cw.querySelector('b').textContent=t.spot.name;
   const tb=$('trybtn');
   if(tb){tb.disabled=!!VISITOR;tb.textContent=VISITOR?'✓ Showing your sky' :'Use my location';}
   renderCallTimeline(t,dec,j.location?j.location.timezone:null);
   const wb=$('weekbest');
   // Best *ahead*, not best overall: after tonight's window passes the
   // call rolls to tomorrow, and the week's top score may be the evening
   // just gone — inviting a judge to preview a sunset already over.
   // Pick the strongest day from the displayed call day onward instead.
   const bd=(j.week||[]).filter(d=>d.date>=t.date)
    .reduce((a,d)=>!a||d.score>a.score?d:a,null);
   const showBest=bd&&bd.score>=60&&bd.date!==t.date&&
    !(dec==='SKIP'&&c.better_day&&c.better_day.date===bd.date);
   wb.hidden=!showBest;
   if(showBest){
    wb.innerHTML='★ '+(tm?'Best ahead':'Week’s best')+
     ' <b>'+fmtDay(bd.date)+' · '+bd.score+'/100</b>'+
     (bd.leave_by?' · leave '+bd.leave_by:'')+' ›';
    wb.setAttribute('aria-label','Preview '+(tm?'the best evening ahead':'the week’s best evening')+', '+fmtDay(bd.date)+', scoring '+bd.score+' of 100');
    const bi=(j.week||[]).findIndex(d=>d.date===bd.date);
    wb.onclick=()=>{if(bi>=0)previewDay(bi)};
   }}
  if(j.memory){$('memory').innerHTML='<span class="nb-label">Agent memory</span> — <span></span>';
   $('memory').lastElementChild.textContent=j.memory.summary;}else $('memory').innerHTML='';
  ['memory','evolution','selfaudit'].forEach(id=>$(id).style.minHeight='0');
  EVOLUTION=j.forecast_evolution||null; renderEvolution(EVOLUTION);
  AUDIT=j.self_audit||null;
  if(AUDIT){$('selfaudit').innerHTML='<span class="nb-label">Self-audit</span> — <span></span>';
   $('selfaudit').lastElementChild.textContent=AUDIT.summary;}else $('selfaudit').innerHTML='';
  WEEKPLAN=j.week_plan||null; renderWeekPlan(WEEKPLAN);
  DAWN=j.dawn_patrol||null;
  if(DAWN&&DAWN.tomorrow){const m=DAWN.tomorrow;
   $('dawncard').style.display='block';
   if(DAWN.subtitle)$('dawnSubtitle').textContent=DAWN.subtitle;
   if(DAWN.evening_label)$('dawnEveningLabel').textContent=DAWN.evening_label;
   if(DAWN.dawn_label)$('dawnLabel').textContent=DAWN.dawn_label;
   $('dawnTonightBar').style.width=DAWN.tonight_score+'%';
   $('dawnTonightMeta').innerHTML=`<b>${DAWN.tonight_score}</b>/100 · 🌇 ${DAWN.tonight_sunset}`;
   $('dawnTomorrowBar').style.width=m.score+'%';
   $('dawnTomorrowMeta').innerHTML=`<b>${m.score}</b>/100 · 🌅 ${m.sunrise}`;
   $('dawnHeadline').textContent=DAWN.headline;
   $('dawnDetail').textContent=DAWN.detail+
    ` Best dawn window ${m.best_window} · face ${m.compass_degrees}° ${m.compass} ${m.compass_zh}.`;
  }else{$('dawncard').style.display='none';}
  $('locstatus').textContent='Showing '+(j.location?j.location.label:'demo location')+
   (j.location?' ('+j.location.timezone+')':'')+' · data '+j.data_age_minutes+' min old'+
   (VISITOR?' · not stored':'');
  if(j.calendar_feed){const f=j.calendar_feed;
   $('feedStatus').textContent=`📆 Calendar feed: ${f.go_sunsets} GO sunset${f.go_sunsets===1?'':'s'} + ${f.go_sunrises} GO sunrise${f.go_sunrises===1?'':'s'} in the next 7 days — subscribe once and only those (60+) ever reach your calendar.`;}
  $('savebtn').disabled=VISITOR;
  $('saved').textContent=VISITOR?'Journal stays with the agent’s home location.':'';
  render(j.today,0); renderReview(j.phrase_review); if(!stale)hist();
 // After tonight's window the call card already rolls to tomorrow —
 // bring the detail cards with it, or the page argues with itself:
 // GO 74 up top, then a closed evening's stay-home verdict, grey sky
 // strip and past leave-by below. Today's render stays as the
 // fallback if tomorrow's detail cannot load; offline keeps the
 // saved tonight untouched.
 if(!stale&&j.week&&j.week[1]&&Date.now()>Date.parse(j.today.best_end_iso))
  previewDay(1);
  if(!TICKING){TICKING=true;setInterval(tick,1000);}
  if(stale){
   const when=new Date(stale.saved_at);
   $('locstatus').textContent='📴 Offline / data unreachable — showing the last forecast saved '+
    when.toLocaleTimeString([],{hour:'2-digit',minute:'2-digit'})+
    ' ('+staleAge(Date.now()-stale.saved_at)+' old) for '+
    (stale.label||'this place')+'. Scores may have changed since. ';
   const b=document.createElement('button');
   b.textContent='Retry now'; b.onclick=()=>load();
   $('locstatus').appendChild(b);
   $('savebtn').disabled=true;
  }
}
function mark(btn){document.querySelectorAll('#locbar button').forEach(b=>b.classList.remove('on'));
 if(btn)btn.classList.add('on');}
function preset(btn,lat,lon,tz,label){mark(btn);
 LOC=lat===null?'':'?'+new URLSearchParams({lat,lon,tz,label}); load();}
function useMyLocation(btn){mark(btn);
 const say=m=>{$('locstatus').textContent=m;const ts=$('trystatus');if(ts)ts.textContent=m;};
 if(!navigator.geolocation){say('Geolocation is not available in this browser.');return;}
 say('Asking your browser for location…');
 navigator.geolocation.getCurrentPosition(p=>{
  const lat=p.coords.latitude.toFixed(2), lon=p.coords.longitude.toFixed(2); // ~1 km, on purpose
  const tz=Intl.DateTimeFormat().resolvedOptions().timeZone||'UTC';
  LOC='?'+new URLSearchParams({lat,lon,tz,label:'Your location'}); load();
 },()=>{say('Location permission declined — pick a city below instead.');},
 {timeout:10000});}
const SCAN_CITIES=[['London',51.51,-0.13,'Europe/London'],
 ['New York',40.71,-74.01,'America/New_York'],
 ['Tokyo',35.68,139.69,'Asia/Tokyo'],
 ['Sydney',-33.87,151.21,'Australia/Sydney']];
async function scanCities(btn){
 btn.disabled=true; $('cityscan').innerHTML='<p class="muted">Scoring four skies…</p>';
 const settled=await Promise.allSettled(SCAN_CITIES.map(async([label,lat,lon,tz])=>{
  const r=await fetch('/api/today?'+new URLSearchParams({lat,lon,tz,label}));
  if(!r.ok)throw new Error(label);
  const j=await r.json();
  // A city whose window already ended (Sydney, Tokyo late in the day)
  // shows tomorrow's call, not a stale verdict for a sunset already gone.
  const nc=(j.agent_call&&j.agent_call.window_passed)?j.agent_call.next_call:null;
  return nc?{label,score:nc.score,sunset:nc.sunset,date:nc.date,
             call:nc.decision+' tomorrow'}
           :{label,score:j.today.score,sunset:j.today.sunset,date:j.today.date,
             call:j.agent_call?j.agent_call.decision:''};
 }));
 const rows=settled.filter(s=>s.status==='fulfilled').map(s=>s.value)
                   .sort((a,b)=>b.score-a.score);
 const failed=settled.length-rows.length;
 if(!rows.length){
  $('cityscan').innerHTML='<p class="muted">⚠️ The scan came back empty — weather data is taking a break. Try again in a bit.</p>';
 }else{
  $('cityscan').innerHTML=rows.map((c,i)=>
   `<div class="cityrow${i===0?' best':''}"><span class="cityname">${i===0?'🏆 ':''}${c.label}</span>`+
   `<span class="bar"><i style="width:${c.score}%"></i></span>`+
   `<span class="citymeta"><b>${c.score}</b>/100 · ${c.call} · 🌇 ${c.sunset}</span></div>`).join('')+
   `<p class="muted" style="margin:10px 0 0">Best sky in the scan: <b>${rows[0].label}</b> (${rows[0].score}/100, sunset ${rows[0].sunset} local, ${rows[0].date}).`+
   (failed?` ${failed} ${failed===1?'city':'cities'} could not be scored this time.`:'')+'</p>';
 }
 btn.disabled=false; btn.textContent='🔭 Scan again';
}
function renderTwilight(){
 const tw=T.twilight, box=$('twilight');
 if(!tw||!tw.phases){box.innerHTML='';return;}
 const cols={golden_start:'#ffd166',sunset:'#ff7b54',civil_dusk:'#5b7fd4',
  nautical_dusk:'#2c3e70',astronomical_dusk:'#10162e'};
 const have=tw.phases.filter(p=>p.minutes_from_sunset!=null);
 const lo=Math.min(...have.map(p=>p.minutes_from_sunset)),
       hi=Math.max(...have.map(p=>p.minutes_from_sunset),lo+1);
 const strip=have.map((p,i)=>{
  const next=have[i+1]?have[i+1].minutes_from_sunset:hi;
  const w=Math.max(2,100*(next-p.minutes_from_sunset)/(hi-lo));
  return `<i style="width:${w}%;background:${cols[p.key]||'#888'}"
   title="${p.label} ${p.time}"></i>`;}).join('');
 box.innerHTML='<b>🌆 Twilight timeline</b> <span class="muted">— golden hour to true night, from solar geometry</span>'+
  `<div class="strip" role="img" aria-label="Twilight phases from golden hour to astronomical dusk">${strip}</div>`+
  '<div class="phases">'+tw.phases.map(p=>
   `<span>${p.icon} ${p.label} <b>${p.time||'— tonight the sun never sinks that far'}</b></span>`).join('')+'</div>'+
  (tw.blue_hour_minutes!=null?
   `<div class="muted" style="margin-top:6px">🔵 Blue hour lasts about ${tw.blue_hour_minutes} min after sunset — `+
   'the afterglow sweet spot for city lights against a deep-blue sky.</div>':'')+
  (T.moon?`<div style="margin-top:8px">${T.moon.icon} <b>${T.moon.phase}</b> · `+
   `${T.moon.illumination_pct}% lit · `+
   (T.moon.days_to_full===0?'full tonight':T.moon.days_to_new===0?'new tonight':
    T.moon.days_to_full<T.moon.days_to_new?
    `full in ${T.moon.days_to_full} day${T.moon.days_to_full===1?'':'s'}`:
    `new in ${T.moon.days_to_new} day${T.moon.days_to_new===1?'':'s'}`)+
   `</div><div class="muted">After the afterglow: ${T.moon.verdict}.</div>`:'');
}
function drawSunPath(){
 if(!T||!T.sunrise_iso)return;
 const sr=new Date(T.sunrise_iso), ss=new Date(T.sunset_iso),
       gs=new Date(T.best_start_iso), now=new Date();
 const f=t=>Math.max(0,Math.min(1,(t-sr)/(ss-sr)));
 const pt=v=>{const a=Math.PI*(1-v);
   return [160+135*Math.cos(a),115-135*Math.sin(a)];};
 const [gx,gy]=pt(f(gs)), [ex,ey]=pt(1), [nx,ny]=pt(f(now));
 $('goldenArc').setAttribute('d',`M${gx.toFixed(1)} ${gy.toFixed(1)} A135 135 0 0 1 ${ex} ${ey}`);
 const dot=$('sunDot'); dot.setAttribute('cx',nx.toFixed(1)); dot.setAttribute('cy',ny.toFixed(1));
 dot.setAttribute('opacity',now<sr||now>ss?'.45':'1');
 $('sunriseLabel').textContent='🌅 '+T.sunrise;
 $('sunsetLabel').textContent='🌇 '+T.sunset;
 $('sunpathLabel').textContent=now<sr?`Before sunrise — golden hour starts ${T.best_window.split('–')[0]}`
  :now>ss?'The sun is down for '+T.date.slice(5)
  :`☀️ ${Math.round(100*f(now))}% of daylight gone · golden hour (gold arc) starts ${T.best_window.split('–')[0]}`;
}
// Right-now coach: the agent turns the static plan into one live instruction
// for this exact minute — pack, leave, ride, settle, shoot, stay for the
// afterglow, head home — and mirrors it into the tab title, so a background
// tab still tells you when to move. Times come from the plan's ISO stamps
// (place timezone included), so the minute maths is right wherever you are.
function renderNowPhase(now){
 const box=$('nowphase'); if(!box||!T)return;
 const mins=d=>Math.max(0,Math.round((d-now)/60000));
 const hm=m=>m>=60?Math.floor(m/60)+'h'+(m%60?' '+(m%60)+'m':''):m+' min';
 let html,title='Golden Hour Coach 🌇';
 if(!WEEK.length||T.date!==WEEK[0].date){
  html='🗓️ <b>Planning ahead</b> — you are previewing '+T.date.slice(5)+
   '; the live right-now coach follows today.';
 }else{
  const buf=(T.ride_wind&&T.ride_wind.leave_buffer_minutes)||0;
  const leave=new Date(new Date(T.leave_iso)-buf*60000);
  const gs=new Date(T.best_start_iso), ss=new Date(T.sunset_iso),
        ge=new Date(T.best_end_iso), arrive=new Date(gs-10*60000);
  const face=T.compass_degrees+'° '+T.compass;
  const lb=T.leave_by.split(':').map(Number);
  const leaveClock=String(Math.floor((lb[0]*60+lb[1]-buf+1440)%1440/60)).padStart(2,'0')+
   ':'+String((lb[0]*60+lb[1]-buf+1440)%60).padStart(2,'0');
  if(T.score<40){
   if(now<gs){html='🪟 <b>Stay-home evening</b> ('+T.score+'/100) — no ride; glance '+
     face+' around '+T.sunset+', in '+hm(mins(ss))+'.';
    title='🪟 Glance '+face+' at '+T.sunset+' · '+T.score+'/100';}
   else if(now<=ge){html='🪟 <b>Window glance, now</b> — face '+face+
     '; the glow fades by '+T.best_window.split('–')[1]+'.';
    title='🪟 Window glance now · '+T.score+'/100';}
   else{html='🌙 <b>Done for today</b> — save the ride for a better sky.'+
     (WEEK[1]?' Tomorrow scores '+WEEK[1].score+'/100, leave by '+WEEK[1].leave_by+'.':'');}
  }else if(now<new Date(leave-30*60000)){
   html='⏳ <b>Not yet</b> — leave in '+hm(mins(leave))+' (by '+leaveClock+
    (buf?', incl. '+buf+' min headwind buffer':'')+') for '+T.spot.name+
    '. Pack the kit and practise today’s phrase meanwhile.';
   title='🚲 Leave in '+hm(mins(leave))+' · '+T.score+'/100';
  }else if(now<leave){
   html='🎒 <b>Almost time</b> — leave in '+hm(mins(leave))+' for '+T.spot.name+
    '. Lights charged, face '+face+' when you get there.';
   title='🎒 Leave in '+hm(mins(leave))+' · '+T.score+'/100';
  }else if(now<arrive){
   html='🚲 <b>Ride now</b> — you should be on your way to '+T.spot.name+
    ' ('+T.spot.ride_minutes+' min); golden hour starts '+T.best_window.split('–')[0]+'.';
   title='🚲 Ride now · golden hour '+T.best_window.split('–')[0];
  }else if(now<gs){
   html='📍 <b>Settle in</b> — golden hour starts in '+hm(mins(gs))+
    '. Face '+face+', frame a foreground silhouette.';
   title='📍 Golden hour in '+hm(mins(gs))+' · face '+face;
  }else if(now<ss){
   html='🌇 <b>Golden hour is live</b> — sunset in '+hm(mins(ss))+' at '+T.sunset+
    ', face '+face+'. This is the light you came for.';
   title='🌇 Sunset in '+hm(mins(ss))+' · face '+face;
  }else if(now<=ge){
   html='🔥 <b>Afterglow — don’t leave yet</b> — '+(T.peak_glow?
    'peak glow ≈ '+T.peak_glow.peak_time+' ('+T.peak_glow.relative+'); ':'')+
    'the window closes in '+hm(mins(ge))+'.';
   title='🔥 Afterglow · '+hm(mins(ge))+' left';
  }else{
   html='🌙 <b>Done — head home</b>, lights on. Rate the sky you got below so '+
    'the agent calibrates.'+(WEEK[1]?' Tomorrow scores '+WEEK[1].score+
    '/100, leave by '+WEEK[1].leave_by+'.':'');
  }
 }
 if(box.dataset.txt!==html){box.dataset.txt=html;box.innerHTML=html;}
 if(document.title!==title)document.title=title;
}
function tick(){
 updateCallTimelineNow();
 if(!T)return;
 drawSunPath();
 renderNowPhase(new Date());
 const fmt=s=>`${String(Math.floor(s/3600)).padStart(2,'0')}:${String(Math.floor(s%3600/60)).padStart(2,'0')}:${String(s%60).padStart(2,'0')}`;
 let start=new Date(T.best_start_iso), end=new Date(T.best_end_iso), now=new Date();
 let label='';
 if(now>end && WEEK.length>1 && T.date===WEEK[0].date){ // today is done -> tomorrow
   start=new Date(WEEK[1].best_start_iso); end=new Date(WEEK[1].best_end_iso); label='tomorrow ';
 }
 if(now<start) $('count').textContent=fmt(Math.floor((start-now)/1000))+' until '+label+'golden hour';
 else if(now<=end) $('count').textContent='🌇 Golden hour is on — '+fmt(Math.floor((end-now)/1000))+' left, go!';
 else $('count').textContent='🌙 Golden hour has passed for '+T.date.slice(5);
}
async function hist(){
 let j;
 try{j=await (await fetch('/api/history?summary=1',{signal:AbortSignal.timeout?AbortSignal.timeout(12000):undefined})).json();}
 catch(e){$('hist').innerHTML='<span class="muted">🤖 Journal history unreachable right now.</span>';
  $('boxproof').innerHTML='📦&nbsp;<b>Journaled by the agent itself</b> — daily entries saved with no human in the loop → Journal';return;}
 if(j.agent&&j.agent.entries&&j.history.length){const last=j.history[0].date;
  $('proof').innerHTML=' · journaled '+fmtDay(last)+'<em> by itself</em>';
  $('navstatus').innerHTML='\u2713 '+j.agent.entries+' journal entries saved by itself · next self-run <b>'+j.agent.next_run.slice(11,16)+'</b>'+(j.agent.timezone?' '+j.agent.timezone.replace(/_/g,' '):'');}
 {const bp=$('boxproof');
  if(j.box_files&&j.box_files.length){const latest=[...j.box_files].filter(f=>/golden-hour-\d{4}-/.test(f)).sort().slice(-1)[0]||[...j.box_files].sort().slice(-1)[0];
   bp.innerHTML='📦 <b>Live in Box:</b> '+j.box_files.length+' files · latest '+latest+' · written by the agent itself → Journal';}
  else bp.innerHTML='📦&nbsp;<b>Journaled by the agent itself</b> — '+(j.agent?j.agent.entries+' entries':'daily entries')+' saved with no human in the loop → Journal';}
 if(j.agent) $('hist').innerHTML=`<span class="muted">🤖 Agent status: ${j.agent.entries} journal entries · last saved by ${j.agent.last_saved_by||'—'} · next self-run ${j.agent.next_run.replace('T',' ')}${j.agent.timezone?' '+j.agent.timezone.replace(/_/g,' '):''}</span><br>`;
 else $('hist').innerHTML='';
 if(j.memory&&j.memory.days) $('hist').innerHTML+=`<span class="muted">🧠 Agent memory: ${j.memory.summary}</span><br>`;
 $('hist').innerHTML+=(j.history.length?j.history.map(r=>
  `${r.date} · <b>${r.score}/100</b> ${r.verdict} · sunset ${r.sunset} · saved by ${r.saved_by||'manual'}`).join('<br>')
  :'No entries yet.')+(j.box_files.length?`<br><span class="muted">In Box: ${j.box_files.join(', ')}</span>`:'');
}
async function save(){
 $('saved').textContent='saving…';
 const j=await (await fetch('/api/today',{method:'POST'})).json();
 $('saved').textContent='journal: '+j.journal.saved_via; hist();
}
function horizonPick(v,quiet){
 v=Math.min(10,Math.max(0,parseInt(v,10)||0));
 if(!quiet){try{localStorage.setItem('ghc-horizon-deg',String(v));}catch(e){}}
 const deg=$('horizonDeg'), out=$('horizonPick');
 if(deg)deg.textContent=v+'°';
 if(!out||!T||!T.horizon||!T.horizon.rows)return;
 const r=T.horizon.rows.find(x=>x.angle_deg===v)||T.horizon.rows[0];
 if(!r){out.textContent='';return;}
 out.innerHTML=v===0?`🏙️ Flat horizon: the disc sets at the printed sunset <b>${T.sunset}</b> — be framed by <b>${r.framed_by}</b>.`
  :`🏙️ A <b>${v}°</b> skyline hides the disc at <b>${r.disc_hidden}</b> — <b>${r.minutes_before_sunset} min</b> before the printed sunset. Be framed by <b>${r.framed_by}</b>; colour above the skyline can still peak later.`;
}
async function copyPlan(btn){
 const lines=[`🌇 Golden Hour Coach — ${T.date}: ${T.score}/100, ${T.verdict}`,
  ...(T.briefing?['🎙️ '+T.briefing.text]:[]),
  ...(T.storm&&T.storm.level!=='clear'?['⛈️ '+T.storm.headline+' '+T.storm.detail]:[]),
  ...(T.plan||[]).map(s=>`${s.time} ${s.icon} ${s.text}`),
  ...(SEL===0&&EVOLUTION?['📈 Forecast evolution: '+EVOLUTION.summary]:[]),
  ...(SEL===0&&AUDIT&&AUDIT.pairs?['🪞 Self-audit: '+AUDIT.summary]:[]),
  ...((T.kit||[]).length?['🎒 Pack: '+T.kit.map(k=>k.item).join(', ')]:[]),
  ...(T.ride_wind?['🚲 Ride wind: '+T.ride_wind.summary]:[]),
  ...(T.glare&&['high','medium'].includes(T.glare.level)?['🕶️ '+T.glare.headline+' '+T.glare.actions.map(a=>a.icon+' '+a.text).join(' ')]:[]),
  ...(T.ride_home&&T.ride_home.applicable?['🏡 '+T.ride_home.headline+' '+T.ride_home.checks.map(c=>c.icon+' '+c.text).join(' ')]:[]),
  ...(T.fog_frost&&['high','medium'].includes(T.fog_frost.level)?['🌫️ '+T.fog_frost.headline+' '+T.fog_frost.detail+' '+T.fog_frost.actions.map(a=>a.icon+' '+a.text).join(' ')]:[]),
  ...(T.ground&&['puddles','wet'].includes(T.ground.state)?['💧 '+T.ground.headline+' '+T.ground.actions.map(a=>a.icon+' '+a.text).join(' ')]:[]),
  ...(T.lens_dew&&['high','medium'].includes(T.lens_dew.level)?[T.lens_dew.headline+' '+T.lens_dew.actions.map(a=>a.icon+' '+a.text).join(' ')]:[]),
  ...(T.smoke_haze&&['hazy','smoky','thick'].includes(T.smoke_haze.level)?[T.smoke_haze.headline+' '+T.smoke_haze.actions.map(a=>a.icon+' '+a.text).join(' ')]:[]),
  ...(T.mirror&&['promising','possible'].includes(T.mirror.level)?[T.mirror.headline+' '+T.mirror.actions.map(a=>a.icon+' '+a.text).join(' ')]:[]),
  ...(T.first_stars&&['promising','possible'].includes(T.first_stars.level)?[T.first_stars.headline+' '+T.first_stars.actions.map(a=>a.icon+' '+a.text).join(' ')]:[]),
  ...(T.meteor&&['promising','possible','upcoming'].includes(T.meteor.level)?['☄️ '+T.meteor.headline+' '+T.meteor.actions.map(a=>a.icon+' '+a.text).join(' ')]:[]),
  ...(T.aurora&&['promising','possible','watch'].includes(T.aurora.level)?['🌌 '+T.aurora.headline+' '+T.aurora.actions.map(a=>a.icon+' '+a.text).join(' ')]:[]),
  ...(T.iss&&['promising','possible'].includes(T.iss.level)?['🛰️ '+T.iss.headline+' '+T.iss.actions.map(a=>a.icon+' '+a.text).join(' ')]:[]),
  ...(T.snow&&['high','medium','low'].includes(T.snow.level)?['❄️ '+T.snow.headline+' '+T.snow.actions.map(a=>a.icon+' '+a.text).join(' ')]:[]),
  ...(T.barometer&&['falling_fast','rising_fast','falling','rising'].includes(T.barometer.trend)?['🧭 '+T.barometer.headline+' '+T.barometer.actions.map(a=>a.icon+' '+a.text).join(' ')]:[]),
  ...(T.uv&&['high','moderate'].includes(T.uv.level)?['🧴 '+T.uv.headline+' '+T.uv.actions.map(a=>a.icon+' '+a.text).join(' ')]:[]),
  ...(T.thermal&&['high','moderate'].includes(T.thermal.level)?['🌡️ '+T.thermal.headline+' '+T.thermal.actions.map(a=>a.icon+' '+a.text).join(' ')]:[]),
  ...(T.daylight?['☀️ '+T.daylight.headline+' '+T.daylight.detail]:[]),
  ...(T.optical&&['promising','possible'].includes(T.optical.level)?['🎀 '+T.optical.headline+' '+T.optical.actions.map(a=>a.icon+' '+a.text).join(' ')]:[]),
  ...(T.sun_disc&&['promising','possible'].includes(T.sun_disc.level)?['🟢 '+T.sun_disc.headline+' Contacts: '+T.sun_disc.contacts.map(c=>c.time+' '+c.label).join(' · ')+' '+T.sun_disc.actions.map(a=>a.icon+' '+a.text).join(' ')]:[]),
  ...(T.planets&&['promising','possible'].includes(T.planets.level)?['🪐 '+T.planets.headline+' '+T.planets.planets.map(x=>x.name+': '+x.note).join(' · ')+' '+T.planets.actions.map(a=>a.icon+' '+a.text).join(' ')]:[]),
  ...(T.dark_sky&&['promising','possible'].includes(T.dark_sky.level)?['🔭 '+T.dark_sky.headline+' '+T.dark_sky.actions.map(a=>a.icon+' '+a.text).join(' ')]:[]),
  ...(T.moonrise&&['golden','possible','evening'].includes(T.moonrise.level)?['🌕 '+T.moonrise.headline+' '+T.moonrise.actions.map(a=>a.icon+' '+a.text).join(' ')]:[]),
  ...(T.compass_declination?['🧭 Compass correction: '+T.compass_declination.headline+' '+T.compass_declination.detail]:[]),
  ...(()=>{if(!T.horizon||!T.horizon.rows||!T.horizon.rows.length)return[];
   let v=3;try{v=Math.min(10,Math.max(0,parseInt(localStorage.getItem('ghc-horizon-deg')||'3',10)||0));}catch(e){}
   const r=T.horizon.rows.find(x=>x.angle_deg===v); if(!r)return[];
   return[`🏙️ Horizon: my ${v}° skyline hides the disc at ${r.disc_hidden} (${r.minutes_before_sunset} min before the printed sunset) — be framed by ${r.framed_by}.`];})(),
  ...(T.peak_glow?['🔥 '+T.peak_glow.headline]:[]),
  ...(T.camera?['📷 '+T.camera.headline+' Sky: '+T.camera.rows[0].settings.text+
    ' · Silhouette: '+T.camera.rows[1].settings.text+
    ' · Afterglow '+T.camera.rows[3].time+': '+T.camera.rows[3].settings.text]:[]),
  ...(T.long_exposure?['🎞️ '+T.long_exposure.headline+' Recipes: '+T.long_exposure.rows.map(r=>r.target_seconds+'s '+r.recipe).join(' · ')]:[]),
  ...(T.shadow?['👤 '+T.shadow.headline+' Setups: '+T.shadow.setups.map(s=>s.name+' facing '+s.camera_degrees+'° '+s.camera_compass).join(' · ')]:[]),
  ...(T.rainbow&&T.rainbow.chance_pct>=10?[`🌈 Rainbow watch ${T.rainbow.check_window}: ${T.rainbow.chance_pct}% chance facing ${T.rainbow.look_degrees}° ${T.rainbow.look_compass} — ${T.rainbow.headline}`]:[]),
  ...(T.decision_trigger?['⏰ Recheck trigger: '+T.decision_trigger.headline]:[]),
  ...(T.contingency?['🛟 '+T.contingency.headline,
    ...T.contingency.branches.map(b=>`${b.icon} ${b.label} — if ${b.condition.charAt(0).toLowerCase()+b.condition.slice(1)}: ${b.action}`)]:[]),
  ...(T.model_check&&T.model_check.available?['🧪 Second opinion: '+T.model_check.headline]:[]),
  ...(T.spot_options?['🏁 Spot ranking: '+T.spot_options.options.map(o=>o.name+' '+o.fit).join(' · ')+'. '+T.spot_options.switch_if]:[]),
  ...(selectedBudget()?['⏱️ '+selectedBudget().budget_minutes+'-min budget: '+selectedBudget().headline+' Leave '+selectedBudget().leave_by+', back by '+selectedBudget().back_by+'.']:[]),
  ...(T.moon?[`${T.moon.icon} ${T.moon.phase}, ${T.moon.illumination_pct}% lit — ${T.moon.verdict}`]:[]),
  ...(T.palette?['🎨 Predicted palette: '+T.palette.stops.map(s=>s.hex).join(' ')]:[]),
  ...(T.colour_clock?['🕰️ Colour clock: '+T.colour_clock.phases.map(x=>x.label+' '+x.time).join(' → ')+'. '+T.colour_clock.headline]:[]),
  ...(DAWN?[`🌅 Dawn patrol: ${DAWN.headline}`]:[]),
  ...(WEEKPLAN?[`🗓️ Week planner: ${WEEKPLAN.headline}`]:[]),
  `🏎️ Phrase: “${T.phrase.en}”`];
 try{await navigator.clipboard.writeText(lines.join('\n'));
  btn.textContent='✅ Copied';}catch(e){btn.textContent='Copy failed — select manually';}
 setTimeout(()=>btn.textContent='📋 Copy plan',2000);
}
// Native share: a short invite through the device share sheet, for
// sending tonight's plan to a friend in one tap. The shared URL is
// deliberately origin+path only -- never LOC -- so a visitor's rounded
// coordinates cannot ride along to whoever receives it. Browsers
// without the Web Share API fall back to copying the same invite, and
// a user cancelling the sheet is respected, not second-guessed with a
// clipboard write they did not ask for.
async function sharePlan(btn){
 if(!T)return;
 const url=location.origin+location.pathname;
 const text=`🌇 Golden Hour Coach — ${T.date}: sunset ${T.score}/100 (${T.verdict}), best ${T.best_window}, face ${T.compass_degrees}° ${T.compass}. Leave by ${T.leave_by} for ${T.spot.name}.`;
 const data={title:'Golden Hour Coach',text,url};
 const st=$('shareStatus');
 const done=msg=>{btn.textContent='✅ Shared';st.textContent=msg;
  setTimeout(()=>btn.textContent='📤 Share plan',2500);};
 if(navigator.share&&(!navigator.canShare||navigator.canShare(data))){
  try{await navigator.share(data);
   done('📤 Shared — the link carries no coordinates, so your location stays yours.');return;}
  catch(e){if(e&&e.name==='AbortError'){
    st.textContent='Share cancelled — nothing was sent.';return;}}
 }
 try{await navigator.clipboard.writeText(text+' '+url);
  done('📤 Invite copied — paste it anywhere. The link carries no coordinates.');}
 catch(e){st.textContent='📤 Copy this invite: '+text+' '+url;}
}
function downloadIcs(btn){
 const utc=d=>d.toISOString().replace(/[-:]/g,'').replace(/\.\d{3}/,'');
 const esc=s=>s.replace(/\\/g,'\\\\').replace(/;/g,'\\;').replace(/,/g,'\\,').replace(/\n/g,'\\n');
 const start=new Date(T.score>=40?T.leave_iso:T.best_start_iso), end=new Date(T.best_end_iso);
 const desc=[`Sunset score ${T.score}/100 — ${T.verdict}. Face ${T.compass_degrees}° ${T.compass}.`,
  ...(T.plan||[]).map(s=>`${s.time} ${s.icon} ${s.text}`),
  `F1 phrase: “${T.phrase.en}”`].join('\n');
 const ics=['BEGIN:VCALENDAR','VERSION:2.0','PRODID:-//Golden Hour Coach//EN','BEGIN:VEVENT',
  'UID:golden-hour-'+T.date+'-'+T.score+'@golden-hour-coach','DTSTAMP:'+utc(new Date()),
  'DTSTART:'+utc(start),'DTEND:'+utc(end),
  'SUMMARY:'+esc(`🌇 Golden hour ${T.score}/100 — ${T.spot.name}`),
  'DESCRIPTION:'+esc(desc),'LOCATION:'+esc(T.spot.name),
  'BEGIN:VALARM','TRIGGER:-PT10M','ACTION:DISPLAY','DESCRIPTION:Leave for golden hour','END:VALARM',
  'END:VEVENT','END:VCALENDAR'].join('\r\n');
 const a=document.createElement('a');
 a.href=URL.createObjectURL(new Blob([ics],{type:'text/calendar'}));
 a.download='golden-hour-'+T.date+'.ics'; a.click(); URL.revokeObjectURL(a.href);
 btn.textContent='✅ Calendar file saved';
 setTimeout(()=>btn.textContent='🗓️ Add to calendar (.ics)',2000);
}
// Subscribe feed: the one-tap .ics is a snapshot, /feed.ics is the agent
// on retainer — only GO sunsets and dawn-patrol sunrises (60+) ever land
// in your calendar, and they update or vanish as forecasts change.
async function subscribeFeed(btn){
 const https=location.origin+'/feed.ics'+LOC;
 const webcal=https.replace(/^https?:/,'webcal:');
 const note=VISITOR?' Heads-up: this subscription URL carries your rounded (~1 km) coordinates so the feed knows your sky — share it like a location, or subscribe to the demo location instead.':'';
 try{await navigator.clipboard.writeText(webcal);
  btn.textContent='✅ Subscription link copied';
  $('feedStatus').textContent='📆 Paste it into your calendar app’s “subscribe by URL” (Apple/Outlook take the webcal link as-is; Google Calendar wants the https form: '+https+'). Only 60+ golden hours appear, and the feed refreshes itself.'+note;
 }catch(e){
  $('feedStatus').textContent='📆 Subscribe by URL in your calendar app: '+https+note;}
 setTimeout(()=>btn.textContent='📆 Subscribe — GO evenings only',2500);
}
// Leave-by nudge: an opt-in browser notification at the agent's leave-by
// time (or best-window start on a stay-home day). No account, no push
// server, nothing leaves the browser — but the tab must stay open, and
// the status line says so rather than promising a push it can't send.
let _remindTimer=null,_remindKey=null,_remindLabel='';
function remindTarget(){
 return T.score>=40?{at:new Date(T.leave_iso),when:T.leave_by,
   verb:'leave for '+T.spot.name}
  :{at:new Date(T.best_start_iso),when:T.best_window.split('–')[0],
   verb:'glance '+T.compass_degrees+'° '+T.compass+' from a window'};}
function renderReminder(){
 const btn=$('remindBtn'),st=$('remindStatus'); if(!btn||!T)return;
 if(_remindKey===T.date){btn.textContent='🔕 Cancel reminder';
  st.textContent='🔔 Reminder set — I’ll nudge you at '+_remindLabel+
   '. Keep this tab open; for a closed-tab nudge use the calendar file.';}
 else{btn.textContent='🔔 Remind me to leave';
  if(_remindKey)st.textContent='🔔 A reminder is already set for '+_remindKey.slice(5)+
   ' at '+_remindLabel+' (tap a day, then the button, to move it).';
  else st.textContent='';}
}
function fireReminder(verb,snap){
 const title='🌇 Golden Hour Coach — time to '+verb.split(' ')[0];
 const body='Sunset '+snap.sunset+' · score '+snap.score+'/100 · face '+
  snap.degrees+'° '+snap.compass+'. Time to '+verb+'.';
 try{const n=new Notification(title,{body,tag:'golden-hour-'+snap.date});
  n.onclick=()=>{window.focus();n.close();};}catch(e){}
 $('remindStatus').textContent='🌇 '+body;
 _remindTimer=null;_remindKey=null;$('remindBtn').textContent='🔔 Remind me to leave';
}
async function scheduleReminder(btn){
 const st=$('remindStatus'),{at,when,verb}=remindTarget(),now=new Date();
 if(_remindKey===T.date&&_remindTimer){clearTimeout(_remindTimer);
  _remindTimer=null;_remindKey=null;renderReminder();
  st.textContent='Reminder cancelled.';return;}
 if(at<=now){
  st.textContent=now<=new Date(T.best_end_iso)
   ?'🌇 It’s already time — '+verb+' now (best window '+T.best_window+').'
   :'That moment has passed for '+T.date.slice(5)+' — pick a future day above and set the reminder there.';
  return;}
 if(!('Notification' in window)){
  st.textContent='This browser has no notifications — the calendar (.ics) button above is your nudge instead.';
  return;}
 let perm=Notification.permission;
 if(perm==='default'){try{perm=await Notification.requestPermission();}catch(e){}}
 if(perm!=='granted'){
  st.textContent='Notifications are blocked for this site — allow them in your browser settings, or use the calendar (.ics) button.';
  return;}
 if(_remindTimer)clearTimeout(_remindTimer);
 _remindKey=T.date;_remindLabel=when+' on '+T.date.slice(5);
 const snap={date:T.date,sunset:T.sunset,score:T.score,
  degrees:T.compass_degrees,compass:T.compass};
 _remindTimer=setTimeout(()=>fireReminder(verb,snap),at-now);
 renderReminder();
}
// Field screen: at the spot the compass and countdown are useless if the
// phone sleeps every 30 seconds. Wake Lock keeps the screen on while this
// tab is visible; the browser drops it when the tab hides, so re-acquire
// on return, and auto-release 15 minutes after the best window ends so
// it never quietly eats the battery all night. Nothing leaves the device.
let _wakeLock=null,_wakeWanted=false,_wakeTimer=null,_wakeUntil='';
function renderWake(msg){
 const btn=$('wakeBtn'),st=$('wakeStatus'); if(!btn)return;
 btn.textContent=_wakeWanted?'🌙 Let screen sleep':'🔆 Keep screen awake';
 if(msg!==undefined)st.textContent=msg;
}
async function acquireWake(){
 try{_wakeLock=await navigator.wakeLock.request('screen');
  _wakeLock.addEventListener('release',()=>{_wakeLock=null;
   if(_wakeWanted&&document.visibilityState==='visible')acquireWake();});
  return true;}catch(e){return false;}
}
async function toggleWakeLock(btn){
 if(_wakeWanted){_wakeWanted=false;
  if(_wakeTimer){clearTimeout(_wakeTimer);_wakeTimer=null;}
  if(_wakeLock){try{await _wakeLock.release();}catch(e){} _wakeLock=null;}
  renderWake('Screen can sleep again.');return;}
 if(!('wakeLock' in navigator)){
  renderWake('This browser has no Wake Lock — set your screen timeout longer before you head out.');
  return;}
 _wakeWanted=true;
 if(!await acquireWake()){_wakeWanted=false;
  renderWake('Wake Lock was refused (low battery or browser policy) — keep tapping the screen, or lengthen its timeout.');
  return;}
 let note='🔆 Screen stays awake while this tab is open';
 if(T&&T.best_end_iso){
  const off=new Date(new Date(T.best_end_iso).getTime()+15*60000),now=new Date();
  if(off>now&&off-now<12*3600000){
   _wakeUntil=off.toTimeString().slice(0,5);
   _wakeTimer=setTimeout(()=>{if(_wakeWanted)toggleWakeLock($('wakeBtn'));
    renderWake('🌙 Best window is over — screen released to save battery.');},off-now);
   note+='; I’ll release it at '+_wakeUntil+', 15 min after the best window ('+T.best_window+') ends';
  }else note+=' until you tap again — no auto-release set for this day';
 }
 renderWake(note+'.');
}
document.addEventListener('visibilitychange',()=>{
 if(_wakeWanted&&!_wakeLock&&document.visibilityState==='visible')acquireWake();});
function downloadShare(btn){
 const a=document.createElement('a');
 a.href='/share.svg'+LOC+(LOC?'&':'?')+'day='+SEL;
 a.download='golden-hour-'+T.date+'.svg'; a.click();
 btn.textContent='✅ Share card saved';
 setTimeout(()=>btn.textContent='🎴 Share card (.svg)',2000);
}
// Live phone compass: heading stays in the browser, never sent anywhere.
let _aligned=false,_liveTimer=null;
function showHeading(h){
 window._heading=h;
 const m=$('phoneMarker'); m.style.display='';
 m.setAttribute('transform',`rotate(${h.toFixed(0)} 70 70)`);
 if(!T)return;
 let d=((T.compass_degrees-h+540)%360)-180; // + = turn right, - = turn left
 const el=$('livecompass');
 if(Math.abs(d)<=5){
  el.textContent=`✅ Aligned — you're facing ${Math.round(h)}°, that's the sunset.`;
  if(!_aligned&&navigator.vibrate)navigator.vibrate(60);
  _aligned=true;
 }else{
  _aligned=false;
  el.textContent=`You're facing ${Math.round(h)}° · turn ${d>0?'right':'left'} ${Math.abs(Math.round(d))}° to face the sunset (${T.compass_degrees}°).`;
 }
}
function onOrient(e){
 let h=null;
 if(typeof e.webkitCompassHeading==='number'&&!isNaN(e.webkitCompassHeading))h=e.webkitCompassHeading;
 else if(e.alpha!=null&&(e.absolute||e.type==='deviceorientationabsolute'))h=(360-e.alpha)%360;
 else if(e.alpha!=null)h=(360-e.alpha)%360;
 if(h==null)return;
 if(_liveTimer){clearTimeout(_liveTimer);_liveTimer=null;}
 // circular smoothing so the marker doesn't jitter around north
 const prev=window._heading;
 if(prev!=null){let diff=((h-prev+540)%360)-180;h=(prev+diff*0.35+360)%360;}
 showHeading(h);
}
async function startLiveCompass(btn){
 const el=$('livecompass');
 if(!window.DeviceOrientationEvent){el.textContent='No compass sensor in this browser — use the degrees above with your phone compass app.';return;}
 try{
  if(typeof DeviceOrientationEvent.requestPermission==='function'){
   const r=await DeviceOrientationEvent.requestPermission();
   if(r!=='granted'){el.textContent='Compass permission declined — use the degrees above instead.';return;}
  }
 }catch(e){el.textContent='Compass permission was blocked — use the degrees above instead.';return;}
 window.addEventListener('deviceorientationabsolute',onOrient,true);
 window.addEventListener('deviceorientation',onOrient,true);
 btn.textContent='🧭 Compass live — turn slowly';
 el.textContent='Listening for your compass… hold the phone flat and turn slowly.';
 _liveTimer=setTimeout(()=>{if(window._heading==null)
  el.textContent='No compass reading yet (common on desktop) — on a phone, hold it flat away from metal; or use the degrees above.';},3500);
}
// Daily phrase quiz: answer once per date, score kept in this browser only.
function quizStore(k,v){try{if(v===undefined)return localStorage.getItem(k);
 localStorage.setItem(k,v);}catch(e){return null;}}
function revealPhrase(){
 $('phrase2').textContent=`${T.phrase.zh} · ${T.phrase.pronunciation} · ${T.phrase.note} · e.g. “${T.phrase.example}”`;}
function renderQuiz(){
 const q=T.phrase_quiz, box=$('quiz'), fb=$('quizfeedback');
 box.innerHTML=''; fb.textContent='';
 if(!q){$('quizbox').style.display='none';revealPhrase();return;}
 $('quizbox').style.display='';
 const done=quizStore('ghc-quiz-'+T.date);
 if(done===null) $('phrase2').textContent=T.phrase.pronunciation+' · translation hidden — take the quick check 👇';
 else revealPhrase();
 q.options.forEach((opt,i)=>{
  const b=document.createElement('button'); b.textContent=opt;
  if(done!==null){b.disabled=true;
   if(i===q.answer)b.classList.add('correct');
   else if(String(i)===done)b.classList.add('wrong');}
  else b.onclick=()=>answerQuiz(i,b);
  box.appendChild(b);});
 const score=JSON.parse(quizStore('ghc-quiz-score')||'{"c":0,"n":0}');
 if(done!==null)fb.textContent=(Number(done)===q.answer?'✅ Correct! '
  :'💡 Not quite — the green one is right. This phrase resurfaces in tomorrow’s review deck. ')
  +`Your phrase score: ${score.c}/${score.n} · come back tomorrow for a new one.`;
}
function answerQuiz(i,btn){
 quizStore('ghc-quiz-'+T.date,String(i));
 const score=JSON.parse(quizStore('ghc-quiz-score')||'{"c":0,"n":0}');
 score.n++; if(i===T.phrase_quiz.answer)score.c++;
 quizStore('ghc-quiz-score',JSON.stringify(score));
 renderQuiz();
}
// Sunset feedback loop: ratings live in this browser only (never sent
// anywhere); the agent learns its forecast bias from what you actually saw.
function ratings(){try{return JSON.parse(localStorage.getItem('ghc-ratings')||'{}');}
 catch(e){return {};}}
function renderRating(){
 const future=WEEK.length&&T.date>WEEK[0].date, r=ratings(), mine=r[T.date];
 $('rateDate').textContent=T.date; $('rateForecast').textContent=T.score;
 const slider=$('rateSlider'), btn=$('rateBtn');
 slider.value=mine?mine.actual:T.score; $('rateValue').textContent=slider.value;
 slider.disabled=btn.disabled=future;
 btn.textContent=mine?'Update my rating':'Save my rating';
 const rows=Object.values(r).filter(x=>x&&isFinite(x.actual)&&isFinite(x.forecast));
 let msg=future?`Come back after sunset on ${T.date.slice(5)} to rate that sky.`
  :mine?`You rated ${T.date.slice(5)} ${mine.actual}/100 vs forecast ${mine.forecast}/100.`
  :'No rating yet for this day — slide to what you saw and save it.';
 if(rows.length){
  const bias=Math.round(rows.reduce((s,x)=>s+x.actual-x.forecast,0)/rows.length);
  const adj=Math.max(0,Math.min(100,T.score+bias));
  msg+=` 🧠 From ${rows.length} rated evening${rows.length===1?'':'s'}, my forecast runs `+
   (bias===0?'spot-on for you':`${Math.abs(bias)} points ${bias>0?'pessimistic':'optimistic'} for you`)+
   ` — calibrated expectation for ${T.date.slice(5)}: ${adj}/100 (forecast ${T.score}).`;
 }
 $('rateFeedback').textContent=msg;
}
function saveRating(){
 const r=ratings();
 r[T.date]={forecast:T.score,actual:Number($('rateSlider').value)};
 try{localStorage.setItem('ghc-ratings',JSON.stringify(r));}catch(e){}
 renderRating();
}
// Review deck: past phrases rebuilt by the agent from the date alone.
// Recall first, reveal second — the meaning stays hidden until tapped.
function renderReview(items){
 const box=$('reviewbox'), el=$('review');
 if(!items||!items.length){box.style.display='none';return;}
 box.style.display=''; el.innerHTML='';
 items.forEach(p=>{
  const row=document.createElement('div'); row.className='item';
  const when=document.createElement('span'); when.className='muted';
  when.textContent=(p.days_ago===1?'Yesterday':p.days_ago+' days ago')+' · '+p.date.slice(5);
  const en=document.createElement('span'); en.className='en'; en.textContent=p.en;
  const hear=document.createElement('button'); hear.textContent='🔊';
  hear.setAttribute('aria-label','Hear: '+p.en);
  hear.onclick=()=>speakText(p.en);
  const reveal=document.createElement('button'); reveal.textContent='Show meaning';
  const meaning=document.createElement('div');
  meaning.className='meaning muted'; meaning.style.display='none';
  meaning.textContent=`${p.zh} · ${p.pronunciation} · ${p.note} · e.g. “${p.example}”`;
  reveal.onclick=()=>{const show=meaning.style.display==='none';
   meaning.style.display=show?'':'none';
   reveal.textContent=show?'Hide meaning':'Show meaning';};
  row.append(when,en,hear,reveal,meaning); el.appendChild(row);});
}
let _voiceAudio=null;
async function speakText(text){
 // Deepgram Aura-2 via the Sprites connector; the browser voice is
 // the honest fallback if it is ever unavailable or rate-limited.
 try{
  const r=await fetch('/api/speak',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({text})});
  if(r.ok){const url=URL.createObjectURL(await r.blob());
   if(_voiceAudio)_voiceAudio.pause();
   _voiceAudio=new Audio(url);await _voiceAudio.play();return;}
 }catch(e){}
 if('speechSynthesis' in window){const u=new SpeechSynthesisUtterance(text);u.lang='en-GB';speechSynthesis.speak(u)}
}
function speakBriefing(btn){
 if(!T.briefing){btn.textContent='🔇 Speech not available here';return}
 if(_voiceAudio&&!_voiceAudio.paused){_voiceAudio.pause();btn.textContent='🔊 Hear the briefing';return}
 if('speechSynthesis' in window&&speechSynthesis.speaking){speechSynthesis.cancel();btn.textContent='🔊 Hear the briefing';return}
 btn.textContent='⏹️ Stop briefing';
 speakText(T.briefing.text).finally(()=>{btn.textContent='🔊 Hear the briefing'});
}
function speak(){speakText(T.phrase.en)}
function applyFocus(on){document.body.classList.toggle('focus',on);
 const b=$('focusbtn');if(b){b.setAttribute('aria-pressed',on?'true':'false');
  b.textContent=on?'🔭 Full view':'✨ Focus view';b.classList.toggle('on',on);}}
/* 30-second tour: five stops, each card highlighted in turn. */
var TOUR=[
 ['callcard','The call','GO, MAYBE or SKIP for tonight — with the score broken down point by point, so the agent has to show its working.'],
 ['skycard','The predicted sky','Tonight\u2019s sky simulated from the forecast cloud layers: the sun sits at the exact compass bearing to face, veiled by however much cloud is really there.'],
 ['plancard','The plan','Leave-by time, viewing spot, best window and the ride home — one step-by-step plan, not a weather table. It works for your location too.'],
 ['weekcard','The week ahead','Seven evenings scored the same way, so a poor tonight just means the agent points you at the better evening. Tap any day to preview it.'],
 ['journalcard','Proof it runs itself','Every day at 12:30 the agent scores the evening and writes it into its journal — no human in the loop. This is the record it has kept.']];
var tourAt=-1;
function showTour(){
 var step=TOUR[tourAt],el=$(step[0]);if(!el){endTour();return}
 document.querySelectorAll('.card.tour-on').forEach(function(c){c.classList.remove('tour-on')});
 el.classList.add('tour-on');
 var reduced=window.matchMedia('(prefers-reduced-motion: reduce)').matches;
 el.scrollIntoView({behavior:reduced?'auto':'smooth',block:'start'});
 $('tourtitle').textContent=step[1];$('tourtext').textContent=step[2];
 $('tourstep').textContent=(tourAt+1)+' of '+TOUR.length;
 $('tournext').textContent=tourAt===TOUR.length-1?'Done ✓':'Next →';
}
function startTour(){tourAt=0;$('tourbox').hidden=false;showTour();$('tournext').focus()}
function nextTour(){if(tourAt>=TOUR.length-1){endTour();return}tourAt++;showTour()}
function endTour(){tourAt=-1;$('tourbox').hidden=true;
 document.querySelectorAll('.card.tour-on').forEach(function(c){c.classList.remove('tour-on')});
 var b=$('tourbtn');if(b)b.focus()}
document.addEventListener('keydown',function(e){
 if(e.key==='Escape'&&tourAt>=0)endTour()});
/* Section nav: highlight the part of the evening plan on screen. */
(function(){var links=[].slice.call(document.querySelectorAll('.secnav a'));
var map={};links.forEach(function(a){map[a.getAttribute('href').slice(1)]=a});
if(!('IntersectionObserver' in window))return;
var io=new IntersectionObserver(function(es){es.forEach(function(e){
if(e.isIntersecting){links.forEach(function(a){a.classList.remove('on')});
var a=map[e.target.id];if(a){a.classList.add('on');
var nav=a.parentNode;nav.scrollTo({left:a.offsetLeft-nav.clientWidth/2+a.clientWidth/2,behavior:'smooth'})}}})},
{rootMargin:'-30% 0px -60% 0px'});
Object.keys(map).forEach(function(id){var el=document.getElementById(id);
if(el)io.observe(el)})})();

function toggleFocus(btn){const on=!document.body.classList.contains('focus');
 applyFocus(on);try{localStorage.setItem('ghc-focus',on?'1':'0')}catch(e){}}
try{applyFocus(localStorage.getItem('ghc-focus')==='1')}catch(e){}
if('serviceWorker' in navigator)navigator.serviceWorker.register('/sw.js').catch(()=>{});
load();
</script></html>"""

# Installable PWA: manifest + drawn icon + offline shell. The service worker
# caches only the page shell and icon; forecasts always come from the network
# so an installed copy never shows a stale score as if it were live.
ICON_SVG = """<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 512 512">
<defs><linearGradient id="sky" x1="0" y1="0" x2="0" y2="1">
<stop offset="0" stop-color="#160a2e"/><stop offset=".45" stop-color="#8a2a5b"/>
<stop offset=".78" stop-color="#e0653a"/><stop offset="1" stop-color="#f7b733"/>
</linearGradient></defs>
<rect width="512" height="512" fill="url(#sky)"/>
<circle cx="256" cy="330" r="96" fill="#ffd97a"/>
<rect y="330" width="512" height="182" fill="#1d0b33"/>
<rect x="196" y="356" width="120" height="10" rx="5" fill="#f7b733" opacity=".85"/>
<rect x="222" y="388" width="68" height="8" rx="4" fill="#e0653a" opacity=".8"/>
<rect x="238" y="416" width="36" height="7" rx="3.5" fill="#8a2a5b" opacity=".9"/>
</svg>"""

MANIFEST = {
    "name": "Golden Hour Coach",
    "short_name": "Golden Hour",
    "description": "A personal agent that scores today's sunset, points your compass and plans the ride.",
    "start_url": "/",
    "scope": "/",
    "display": "standalone",
    "background_color": "#160a2e",
    "theme_color": "#8a2a5b",
    "icons": [{"src": "/icon.svg", "sizes": "any", "type": "image/svg+xml",
               "purpose": "any maskable"}],
}

SW_JS = """
const CACHE='ghc-shell-v1';
const SHELL=['/','/icon.svg','/manifest.webmanifest'];
self.addEventListener('install',e=>{e.waitUntil(
  caches.open(CACHE).then(c=>c.addAll(SHELL)).then(()=>self.skipWaiting()))});
self.addEventListener('activate',e=>{e.waitUntil(
  caches.keys().then(ks=>Promise.all(ks.filter(k=>k!==CACHE).map(k=>caches.delete(k))))
  .then(()=>self.clients.claim()))});
self.addEventListener('fetch',e=>{
  const url=new URL(e.request.url);
  if(e.request.method!=='GET'||url.origin!==location.origin)return;
  if(url.pathname.startsWith('/api/')||url.pathname==='/share.svg'||url.pathname==='/feed.ics'||url.pathname==='/briefing.txt')return; // always live
  if(e.request.mode==='navigate'){ // network first, cached shell when offline
    e.respondWith(fetch(e.request).then(r=>{
      const copy=r.clone();caches.open(CACHE).then(c=>c.put('/',copy));return r;
    }).catch(()=>caches.match('/')));
    return;
  }
  e.respondWith(caches.match(e.request).then(hit=>hit||fetch(e.request)));
});
"""

# Agent discovery: other agents (and curious humans with curl) should not
# have to scrape the dashboard to learn the API. /llms.txt is the plain-
# language guide; /.well-known/agent.json is the machine-readable card.
# Both are static, carry no coordinates, and state the privacy contract:
# visitor lat/lon are used for one forecast, never stored or journalled.
LLMS_TXT = """# Golden Hour Coach

> A personal agent on a Fly Sprite. Every day it scores the sunset
> (0-100) from layered-cloud, visibility and rain forecasts, gives the
> exact compass direction to face, plans a bike ride to a viewing spot,
> teaches one F1 English commentary phrase, and journals the evening.

## For agents

- GET /api/today - JSON assessment for the agent's home place: tonight
  in full (score + breakdown, GO/MAYBE/SKIP call, compass degrees,
  leave-by and best-window times, spot, plan steps, phrase, deep-dive
  watches: moon, planets, aurora, ISS, mirror water, smoke haze, first
  stars) plus the week as light summaries. Add ?day=0..6 for one
  forecast day in full. agent_call carries for_date and
  window_passed; once tonight's window ends, agent_call.next_call
  holds tomorrow's decision so you never act on a stale call.
- GET /api/today?lat=<lat>&lon=<lon>&tz=<IANA tz>&label=<name> - same
  assessment for any place. Coordinates are used for that one forecast
  only: never stored, never journalled. Round them to ~1 km first.
- GET /api/history - the agent's own journal and memory (home only).
  Add ?summary=1 for one light row per evening (date, score,
  verdict, sunset, saved_by) instead of every full assessment, and
  ?limit=1..14 to return only the newest evenings; agent.entries
  still reports the full journal total.
- GET /journal.xml - the same journal as a subscribable Atom feed:
  one entry per evening the agent scored (home place only, no
  coordinates), newest first, stable per-date entry ids.
- GET /briefing.txt - the current call in plain text (decision, score,
  compass, leave-by, spot, phrase); after tonight's window ends it
  rolls to tomorrow's call, header noting tonight's closing score.
  Add ?day=0..6 for one named forecast evening exactly (no rollover).
  Same visitor params as /api/today.
- GET /feed.ics - subscribable calendar of GO golden hours only.
  Accepts the same lat/lon/tz/label params; no coordinates in the feed.
- GET /share.svg?day=0..6 - 1200x630 share card for a forecast day.
  No day named = the current call: after tonight's window ends it
  rolls to tomorrow, and the GO/MAYBE/SKIP pill honours the
  thunderstorm veto.
- GET /share.png - static 1200x630 link-preview card (og:image).
- GET /health - {"ok": true, cache_entries, inflight_fetches}.
- GET /.well-known/agent.json - machine-readable version of this guide.
- GET /sitemap.xml - the public pages (dashboard, this guide, agent card).

## Notes

- Scores are a transparent formula, not a promise; each payload carries
  a confidence level and a pre-sunset re-check time.
- Times are local to the assessed place; ISO fields carry the offset.
- Please cache politely: the forecast refreshes on a ~30 min cadence,
  and /api/today sends Cache-Control: private, no-store because URLs
  may carry visitor coordinates.
"""

AGENT_JSON = {
    "name": "Golden Hour Coach",
    "description": ("Personal sunset agent: scores the sunset 0-100, "
                    "gives the compass direction to face, plans the "
                    "ride to a viewing spot, teaches one F1 English "
                    "phrase, and journals each evening."),
    "capabilities": ["sunset-score", "compass-direction", "ride-plan",
                     "week-forecast", "f1-phrase", "journal"],
    "endpoints": [
        {"path": "/api/today", "method": "GET",
         "description": "Full JSON assessment (home place by default)",
         "params": {"lat": "optional, round to ~1 km",
                    "lon": "optional", "tz": "IANA timezone",
                    "label": "display name"}},
        {"path": "/api/history", "method": "GET",
         "description": "Agent journal and memory (home place only)",
         "params": {"summary": "optional 1 for light per-evening rows",
                    "limit": "optional 1..14 newest evenings to return"}},
        {"path": "/journal.xml", "method": "GET",
         "description": "Atom feed of the agent journal, one entry "
                        "per scored evening (home place only)"},
        {"path": "/briefing.txt", "method": "GET",
         "description": "Current call in plain text, no JSON to parse; "
                        "rolls to tomorrow after tonight's window ends",
         "params": {"day": "optional 0..6 named evening, no rollover"}},
        {"path": "/feed.ics", "method": "GET",
         "description": "Calendar feed of GO golden hours only"},
        {"path": "/share.svg", "method": "GET",
         "description": "1200x630 share card, ?day=0..6; no day = current "
                        "call (rolls to tomorrow, honours storm veto)"},
        {"path": "/share.png", "method": "GET",
         "description": "Static 1200x630 link-preview card (og:image)"},
        {"path": "/health", "method": "GET",
         "description": "Liveness plus cache load"},
        {"path": "/llms.txt", "method": "GET",
         "description": "Plain-language agent guide"},
        {"path": "/sitemap.xml", "method": "GET",
         "description": "Public pages for crawlers (no API, no visitor URLs)"},
    ],
    "privacy": ("Visitor coordinates are used for one forecast only, "
                "never stored or journalled; the journal records only "
                "the agent's home place."),
    "auth": "none",
}


def strict_query(raw):
    """parse_qs, but a repeated parameter is a 400, not a silent coin flip.

    ?lat=10&lat=20 used to score the first latitude while the caller
    believed whichever they meant — the same silent-swallow class as
    the ignored ?day= and POST body. Unknown single params (utm_*
    and friends on shared links) still pass through untouched.
    """
    query = urllib.parse.parse_qs(raw)
    for name, values in query.items():
        if len(values) > 1:
            clean = re.sub(r"[^\w-]", "", name)[:32] or "parameter"
            raise ValueError(f"duplicate parameter: {clean}")
    return query

def assess_from_query(query):
    """Home assessment by default; ?lat&lon&tz&label for a visitor's place."""
    if "lat" not in query and "lon" not in query:
        return assess()
    try:
        lat = float(query["lat"][0]); lon = float(query["lon"][0])
    except (KeyError, IndexError, ValueError):
        raise ValueError("lat and lon must be numbers")
    if not (-90 <= lat <= 90 and -180 <= lon <= 180):
        raise ValueError("lat/lon out of range")
    tz_name = query.get("tz", ["UTC"])[0]
    if len(tz_name) > 64 or not _TZ_RE.match(tz_name):
        raise ValueError("invalid timezone")
    if ZoneInfo is not None:
        # Shape alone is not enough: "Not/AZone" passes the regex, then
        # the weather upstream rejects it and the visitor gets a 500
        # blaming the server for their typo. A real IANA zone or a
        # clear 400 — checked here, before any upstream call.
        try:
            ZoneInfo(tz_name)
        except Exception:
            raise ValueError("invalid timezone")
    label = re.sub(r"[^\w \-\.]", "", query.get("label", ["Your location"])[0])[:40] or "Your location"
    return assess(lat, lon, tz_name, label=label)

_HOST_RE = re.compile(r"^[A-Za-z0-9.\-:\[\]]{1,255}$")


def public_origin(headers):
    """Absolute origin for sitemap/robots, from the request itself.

    The Host header is visitor-controlled, so it is only echoed back
    when it looks like a plain hostname[:port]; anything else falls
    back to localhost rather than reflecting markup into XML/text.
    No coordinates or query strings ever enter these URLs.
    """
    host = (headers.get("Host") or "").strip()
    if not _HOST_RE.match(host):
        host = "localhost"
    proto = (headers.get("X-Forwarded-Proto") or "").split(",")[0].strip()
    if proto not in ("http", "https"):
        proto = "http" if host.split(":")[0] in ("localhost", "127.0.0.1") else "https"
    return f"{proto}://{host}"


def sitemap_xml(origin):
    pages = [("/", "daily", "1.0"), ("/journal.xml", "daily", "0.6"),
             ("/llms.txt", "weekly", "0.5"),
             ("/.well-known/agent.json", "weekly", "0.5")]
    urls = "".join(
        f"<url><loc>{origin}{path}</loc><changefreq>{freq}</changefreq>"
        f"<priority>{pri}</priority></url>"
        for path, freq, pri in pages)
    return ('<?xml version="1.0" encoding="UTF-8"?>'
            '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">'
            + urls + "</urlset>")


def journal_atom(origin):
    """The agent's journal as a subscribable Atom feed.

    /api/history is JSON for the dashboard; a feed is how humans and
    other agents actually follow a daily agent — subscribe once and
    each evening's call arrives on its own. One entry per journalled
    date (the last save of the day wins, same as history()), newest
    first, with a stable per-date id so a pre-sunset re-check updates
    the entry instead of duplicating it. Home place only, and the
    entry carries no coordinates — score, verdict, sunset minute,
    compass direction and who saved it, nothing a visitor sent.
    Malformed rows are skipped, never guessed at; an empty journal
    still returns a valid feed.
    """
    entries = []
    feed_updated = None
    for r in history(30):
        day = r.get("date")
        if not isinstance(day, str):
            continue
        try:
            date.fromisoformat(day)
        except ValueError:
            continue
        score = r.get("score")
        score_txt = (f"{round(score)}/100"
                     if isinstance(score, (int, float)) else "unscored")
        verdict = str(r.get("verdict") or "").strip()
        title = f"{day} · {score_txt}" + (f" — {verdict}" if verdict else "")
        updated = None
        try:
            saved = datetime.fromisoformat(str(r.get("saved_at", "")))
            if saved.tzinfo is None:
                saved = saved.replace(tzinfo=TZ)
            updated = saved.isoformat(timespec="seconds")
        except (ValueError, TypeError):
            off = datetime.now(TZ).utcoffset() or timedelta(0)
            sign = "+" if off >= timedelta(0) else "-"
            mins = abs(int(off.total_seconds())) // 60
            updated = (f"{day}T12:30:00{sign}{mins // 60:02d}:"
                       f"{mins % 60:02d}")
        if feed_updated is None:
            feed_updated = updated
        bits = []
        if r.get("sunset"):
            bits.append(f"Sunset {r['sunset']}")
        if isinstance(r.get("compass_degrees"), (int, float)):
            bits.append(f"face {round(r['compass_degrees'])}°"
                        + (f" {r['compass']}" if r.get("compass") else ""))
        if r.get("fire_cloud"):
            bits.append(f"fire cloud {r['fire_cloud']}")
        if r.get("saved_by"):
            bits.append(f"saved by {r['saved_by']}")
        summary = " · ".join(bits) or "Evening scored by the agent."
        entries.append(
            "<entry>"
            f"<title>{xml_escape(title)}</title>"
            f"<id>urn:golden-hour-coach:journal:{xml_escape(day)}</id>"
            f"<updated>{xml_escape(updated)}</updated>"
            f'<link rel="alternate" href="{xml_escape(origin)}/"/>'
            f"<summary>{xml_escape(summary)}</summary>"
            "</entry>")
    if feed_updated is None:
        feed_updated = datetime.now(TZ).isoformat(timespec="seconds")
    return ('<?xml version="1.0" encoding="UTF-8"?>'
            '<feed xmlns="http://www.w3.org/2005/Atom">'
            "<title>Golden Hour Coach — agent journal</title>"
            "<subtitle>One entry per evening the agent scored: sunset "
            "score, verdict and compass direction for its home place."
            "</subtitle>"
            f"<id>{xml_escape(origin)}/journal.xml</id>"
            f'<link rel="self" href="{xml_escape(origin)}/journal.xml"/>'
            f'<link rel="alternate" href="{xml_escape(origin)}/"/>'
            f"<updated>{xml_escape(feed_updated)}</updated>"
            "<author><name>Golden Hour Coach</name></author>"
            + "".join(entries) + "</feed>")

NOT_FOUND_PAGE = """<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Not found — Golden Hour Coach</title>
<meta name="theme-color" content="#8a2a5b">
<link rel="icon" href="/icon.svg" type="image/svg+xml">
<style>
*{box-sizing:border-box}body{margin:0;min-height:100svh;display:grid;place-items:center;
padding:24px;color:#fdf3e3;font:17px/1.55 system-ui,sans-serif;
background:radial-gradient(120% 90% at 50% 108%,#e8703a 0,#8a2a5b 38%,#2a1030 72%,#170a20 100%)}
main{max-width:34rem;text-align:center}
.sun{width:74px;height:37px;margin:0 auto;border-radius:74px 74px 0 0;
background:linear-gradient(#ffd98a,#ff9a4d);box-shadow:0 0 44px #ff9a4d88}
.rule{height:1px;background:linear-gradient(90deg,transparent,#ffd98a99,transparent);margin-bottom:28px}
h1{font-family:Georgia,serif;font-size:clamp(30px,7vw,44px);line-height:1.12;margin:0 0 12px}
p{margin:0 auto 26px;color:#f6ddc4;max-width:28rem}
nav{display:flex;gap:10px;justify-content:center;flex-wrap:wrap}
a{color:#2a1030;background:linear-gradient(#ffd98a,#ffb35c);text-decoration:none;
font-weight:650;padding:11px 18px;border-radius:999px}
a.ghost{color:#ffd98a;background:transparent;box-shadow:inset 0 0 0 1px #ffd98a66}
a:focus-visible{outline:3px solid #fff;outline-offset:3px}
@media (hover:hover){a:hover{filter:brightness(1.07)}}
</style>
<main><div class="sun" aria-hidden="true"></div><div class="rule" aria-hidden="true"></div>
<h1>This page set without us.</h1>
<p>Nothing lives at this address — but tonight's sunset call does.
The agent scores it, points your compass, and says when to leave.</p>
<nav><a href="/">Tonight's call</a>
<a class="ghost" href="/briefing.txt">Plain-text briefing</a>
<a class="ghost" href="/llms.txt">For agents</a></nav></main></html>"""


class H(BaseHTTPRequestHandler):
    # A client that dribbles its request line forever would otherwise
    # hold a handler thread (and a concurrency slot) indefinitely.
    timeout = 20
    # Every response carries an explicit Content-Length (304s are
    # bodyless by definition), so HTTP/1.1 keep-alive is safe: the
    # page, /api/today and /api/history share one connection instead
    # of three. Anything that leaves an unread request body behind
    # sets close_connection, and _send says so on the wire.
    protocol_version = "HTTP/1.1"
    _conn_requests = 0

    def version_string(self):
        # Name the agent, not the runtime: the stdlib default
        # advertises the exact Python version to every scanner.
        return "GoldenHourCoach"

    def send_error(self, code, message=None, explain=None):
        # Malformed requests (bad request line, oversized headers)
        # used to get the stdlib HTML error page with no security
        # headers. Answer in the same JSON shape as everything else.
        # Written by hand, not via _send: on a parse failure
        # self.headers may not exist yet.
        body = json.dumps(
            {"error": message or self.responses.get(code, ("error",))[0]}
        ).encode()
        self.close_connection = True
        # A garbage request line leaves request_version at the
        # HTTP/0.9 default, which silently suppresses the status
        # line and headers — force a real HTTP/1.1 error response.
        self.request_version = "HTTP/1.1"
        try:
            self.send_response(code)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("X-Content-Type-Options", "nosniff")
            self.send_header("Referrer-Policy", "no-referrer")
            self.send_header("Cache-Control", "no-store")
            self.send_header("Connection", "close")
            self.end_headers()
            if getattr(self, "command", None) != "HEAD":
                self.wfile.write(body)
        except (BrokenPipeError, ConnectionResetError):
            pass

    def _drain_request_body(self, include_post=False):
        """Consume a small declared body so keep-alive stays in sync.

        GET/HEAD bodies are meaningless here, but left unread they
        would be parsed as the next request line. Chunked, invalid
        or oversized bodies are not drained — the connection closes
        after this response instead, which _send announces. POST
        keeps its own stricter handling in _post_impl.
        """
        if self.command == "POST" and not include_post:
            return
        if self.headers.get("Transfer-Encoding"):
            self.close_connection = True
            return
        try:
            length = int(self.headers.get("Content-Length") or 0)
        except ValueError:
            length = -1
        if length < 0 or length > MAX_POST_BODY_BYTES:
            self.close_connection = True
        elif length:
            self.rfile.read(length)

    def _guarded(self, handler):
        """Run handler under the concurrency cap (health exempt)."""
        global _active_requests
        self._conn_requests += 1
        if self._conn_requests >= MAX_REQUESTS_PER_CONNECTION:
            self.close_connection = True  # recycle; _send announces it
        self._drain_request_body()
        if len(self.path) > MAX_URL_LENGTH:
            self.close_connection = True
            self._send({"error": "url too long"}, status=414,
                       headers={"Cache-Control": "no-store"})
            return
        if urllib.parse.urlparse(self.path).path == "/health":
            handler()
            return
        if not _request_slots.acquire(timeout=10):
            self.close_connection = True  # body may be unread (POST)
            self._send({"error": "busy — too many visitors right now, "
                                 "try again in a few seconds",
                        "retry_after_seconds": 5},
                       status=503,
                       headers={"Retry-After": "5",
                                "Cache-Control": "no-store"})
            return
        with _lock:
            _active_requests += 1
        try:
            handler()
        finally:
            with _lock:
                _active_requests -= 1
            _request_slots.release()

    # Every path that exists, so a wrong verb on a real page answers
    # 405 with the verbs that page actually accepts, while a wrong
    # verb on a made-up path stays an honest 404.
    KNOWN_GET = {"/", "/health", "/manifest.webmanifest", "/robots.txt",
                 "/icon.svg", "/favicon.ico", "/sw.js", "/sitemap.xml",
                 "/journal.xml", "/llms.txt", "/.well-known/agent.json",
                 "/api/today", "/briefing.txt", "/feed.ics",
                 "/share.png", "/share.svg", "/api/history"}
    KNOWN_POST = {"/api/today", "/api/speak"}

    def _allow_for(self, path):
        verbs = []
        if path in self.KNOWN_GET:
            verbs += ["GET", "HEAD"]
        if path in self.KNOWN_POST:
            verbs.append("POST")
        return ", ".join(verbs)

    def _send_405(self, path):
        self._send({"error": "method not allowed"},
                   status=405,
                   headers={"Allow": self._allow_for(path),
                            "Cache-Control": "no-store"})

    def _method_not_allowed(self):
        self.close_connection = True  # a PUT body would poison keep-alive
        path = urllib.parse.urlparse(self.path).path
        bare = path.rstrip("/") or "/"
        if bare in self.KNOWN_GET or bare in self.KNOWN_POST:
            self._send_405(bare)
        else:
            self._send({"error": "not found"}, status=404,
                       headers={"Cache-Control": "no-store"})

    # Unsupported verbs get the same JSON + security headers as every
    # other response, not BaseHTTPRequestHandler's default HTML 501.
    do_PUT = do_DELETE = do_PATCH = do_OPTIONS = _method_not_allowed

    def _send(self, body, ct="application/json", status=200, headers=None):
        if isinstance(body, (dict, list)):
            body = json.dumps(body, ensure_ascii=False).encode()
        elif isinstance(body, str):
            body = body.encode()
        headers = dict(headers or {})
        # Privacy/safety on every response: no-referrer keeps a visitor's
        # ?lat=&lon= URL out of any Referer header; nosniff stops a
        # browser second-guessing our content types.
        headers.setdefault("X-Content-Type-Options", "nosniff")
        headers.setdefault("Referrer-Policy", "no-referrer")
        # The page is fully self-contained (inline script/style, no
        # external hosts), so lock everything to 'self': no framing
        # (clickjacking), no base-tag hijack, no form posts elsewhere.
        # blob: is needed for the .ics download, data: for icons.
        headers.setdefault(
            "Content-Security-Policy",
            "default-src 'self'; script-src 'self' 'unsafe-inline'; "
            "style-src 'self' 'unsafe-inline'; img-src 'self' data: blob:; "
            "connect-src 'self'; worker-src 'self'; manifest-src 'self'; "
            "base-uri 'none'; form-action 'self'; frame-ancestors 'none'")
        # Geolocation stays available to the page itself (visitor
        # location button); camera/mic/payment are never used.
        headers.setdefault(
            "Permissions-Policy",
            "geolocation=(self), camera=(), microphone=(), payment=()")
        if self.close_connection:
            # HTTP/1.1 clients assume keep-alive unless told otherwise.
            headers.setdefault("Connection", "close")
        if (status == 200 and len(body) > 1024
                and not ct.startswith("image/png")
                and "gzip" in (self.headers.get("Accept-Encoding")
                               or "")):
            # mtime=0: identical payloads compress to identical bytes,
            # so the ETag below is stable across requests.
            body = gzip.compress(body, compresslevel=6, mtime=0)
            headers["Content-Encoding"] = "gzip"
            headers["Vary"] = "Accept-Encoding"
        if status == 200 and self.command in ("GET", "HEAD"):
            etag = '"%s"' % hashlib.sha256(body).hexdigest()[:32]
            headers["ETag"] = etag
            inm = self.headers.get("If-None-Match") or ""
            tags = [t.strip().removeprefix("W/") for t in inm.split(",")]
            if etag in tags or "*" in tags:
                self.send_response(304)
                for k, v in headers.items():
                    self.send_header(k, v)
                self.end_headers()
                return
        self.send_response(status)
        self.send_header("Content-Type", ct)
        self.send_header("Content-Length", str(len(body)))
        for k, v in headers.items():
            self.send_header(k, v)
        self.end_headers()
        if self.command != "HEAD":
            try:
                self.wfile.write(body)
            except (BrokenPipeError, ConnectionResetError):
                pass  # visitor closed the tab mid-download; not an error

    def do_HEAD(self):
        self._guarded(self._get_impl)

    def do_GET(self):
        self._guarded(self._get_impl)

    def _get_impl(self):
        parsed = urllib.parse.urlparse(self.path)
        # A trailing slash on a known page (/briefing.txt/, /api/today/)
        # is a typing habit, not a different resource: send the visitor
        # or agent to the canonical path instead of a dead-end 404.
        # 308 keeps method and query (visitor params included) intact.
        _known = self.KNOWN_GET - {"/"}
        _bare = parsed.path.rstrip("/")
        if parsed.path != _bare and _bare in _known:
            _loc = _bare + (("?" + parsed.query) if parsed.query else "")
            self._send({"redirect": _loc}, status=308,
                       headers={"Location": _loc,
                                "Cache-Control": "public, max-age=86400"})
            return
        try:
            if parsed.path == "/health":
                with _lock:
                    now_ts = time.time()
                    stats = {"cache_entries": len(_caches),
                             "inflight_fetches": len(_inflight),
                             "fresh_fetches_last_min": sum(
                                 1 for t in _fetch_starts
                                 if now_ts - t < 60),
                             "fresh_fetch_budget_per_min":
                                 FETCH_BUDGET_PER_MIN,
                             "active_requests": _active_requests,
                             "max_concurrent_requests":
                                 MAX_CONCURRENT_REQUESTS,
                             "uptime_seconds":
                                 int(time.time() - _STARTED_AT)}
                self._send({"ok": True, **stats})
            elif parsed.path == "/manifest.webmanifest":
                self._send(MANIFEST, "application/manifest+json",
                           headers={"Cache-Control": "public, max-age=3600"})
            elif parsed.path == "/robots.txt":
                # Keep crawlers off the API: /api/today URLs can carry a
                # visitor's coordinates, which must never be indexed.
                self._send("User-agent: *\nAllow: /\nDisallow: /api/\n"
                           f"Sitemap: {public_origin(self.headers)}"
                           "/sitemap.xml\n",
                           "text/plain; charset=utf-8",
                           headers={"Cache-Control": "public, max-age=86400"})
            elif parsed.path in ("/icon.svg", "/favicon.ico"):
                # Browsers probe /favicon.ico even with an SVG icon
                # declared; serve the same artwork instead of a 404.
                self._send(ICON_SVG, "image/svg+xml; charset=utf-8",
                           headers={"Cache-Control": "public, max-age=86400"})
            elif parsed.path == "/sw.js":
                self._send(SW_JS, "text/javascript; charset=utf-8",
                           headers={"Cache-Control": "no-cache",
                                    "Service-Worker-Allowed": "/"})
            elif parsed.path == "/sitemap.xml":
                # Public pages only: /api/ stays out (visitor
                # coordinates must never be indexed), and the origin
                # is rebuilt from a validated Host header.
                self._send(sitemap_xml(public_origin(self.headers)),
                           "application/xml; charset=utf-8",
                           headers={"Cache-Control": "public, max-age=86400"})
            elif parsed.path == "/journal.xml":
                # Subscribable Atom journal (home place only, no
                # coordinates); short cache so a re-check shows up.
                self._send(journal_atom(public_origin(self.headers)),
                           "application/atom+xml; charset=utf-8",
                           headers={"Cache-Control": "public, max-age=900"})
            elif parsed.path == "/llms.txt":
                self._send(LLMS_TXT, "text/plain; charset=utf-8",
                           headers={"Cache-Control": "public, max-age=3600"})
            elif parsed.path == "/.well-known/agent.json":
                self._send(AGENT_JSON,
                           headers={"Cache-Control": "public, max-age=3600"})
            elif parsed.path == "/api/today":
                # Live forecast (and possibly a visitor's coordinates in
                # the URL): never let a shared cache keep it.
                query = strict_query(parsed.query)
                result = assess_from_query(query)
                if "day" in query:
                    try:
                        day = int(query["day"][0])
                    except ValueError:
                        raise ValueError("day must be a number")
                    if not 0 <= day < len(result["week"]):
                        raise ValueError("day out of range")
                    self._send({"day": result["week"][day],
                                "location": result["location"]},
                               headers={"Cache-Control": "private, no-store"})
                else:
                    self._send(public_result(result),
                               headers={"Cache-Control": "private, no-store"})
            elif parsed.path == "/briefing.txt":
                # Plain-text call for agents/widgets/curl. Same visitor
                # params as /api/today, same privacy: private, no-store,
                # and the body carries no coordinates. ?day=0..6 names
                # one forecast evening exactly (no rollover); a bad day
                # is a 400, never silently tonight's briefing.
                query = strict_query(parsed.query)
                day = None
                if "day" in query:
                    try:
                        day = int(query["day"][0])
                    except ValueError:
                        raise ValueError("day must be a number")
                    if not 0 <= day <= 6:
                        raise ValueError("day out of range")
                self._send(briefing_text(assess_from_query(query), day),
                    "text/plain; charset=utf-8",
                    headers={"Cache-Control": "private, no-store"})
            elif parsed.path == "/feed.ics":
                self._send(calendar_feed(
                    assess_from_query(strict_query(parsed.query))),
                    "text/calendar; charset=utf-8",
                    headers={"Cache-Control": "public, max-age=1800",
                             "Content-Disposition":
                                 'inline; filename="golden-hour-coach.ics"'})
            elif parsed.path == "/share.png":
                self._send(SHARE_PNG, "image/png",
                           headers={"Cache-Control":
                                    "public, max-age=86400"})
            elif parsed.path == "/share.svg":
                query = strict_query(parsed.query)
                # No day named = the current call (rolls to tomorrow
                # after tonight's window); explicit day=0..6 is exact.
                day = None
                if "day" in query:
                    try:
                        day = int(query["day"][0])
                    except ValueError:
                        raise ValueError("day must be a number")
                    if not 0 <= day <= 6:
                        raise ValueError("day out of range")
                self._send(share_svg(assess_from_query(query), day),
                           "image/svg+xml; charset=utf-8",
                           headers={"Cache-Control": "public, max-age=300"})
            elif parsed.path == "/api/history":
                now = datetime.now(TZ)
                nxt = now.replace(hour=12, minute=30, second=0, microsecond=0)
                if nxt <= now:
                    nxt += timedelta(days=1)
                query = strict_query(parsed.query)
                limit = None
                if "limit" in query:
                    try:
                        limit = int(query["limit"][0])
                    except ValueError:
                        raise ValueError("limit must be a number")
                    if not 1 <= limit <= 14:
                        raise ValueError("limit out of range")
                hist = history()
                rows = _journal_rows()
                total_entries = len({r["date"] for r in rows
                                     if isinstance(r.get("date"), str)})
                shown = hist[:limit] if limit else hist
                # The dashboard only renders five fields per entry;
                # shipping every full assessment (~48 KB/entry and
                # growing daily) made first load pay for data no
                # screen shows. ?summary=1 trims rows to what the
                # page reads; the bare endpoint stays full for
                # agents that want the whole journal. ?limit=N
                # returns only the newest N evenings without
                # shrinking the reported journal total.
                if query.get("summary") == ["1"]:
                    shown = [{k: r.get(k) for k in
                              ("date", "score", "verdict", "sunset",
                               "saved_by")} for r in shown]
                meta = box_meta()
                self._send({"history": shown,
                            "returned": len(shown),
                            "box_files": [e["name"] for e in meta],
                            "box_meta": meta,
                            "memory": journal_memory(),
                            "agent": {"next_run": nxt.isoformat(timespec="minutes"),
                                      "timezone": TZ_NAME,
                                      "last_saved_by": hist[0].get("saved_by") if hist else None,
                                      "entries": total_entries,
                                      "checkpoints": len(rows)}},
                           headers={"Cache-Control": "private, no-store"})
            elif parsed.path == "/":
                # no-cache + ETag: repeat visits revalidate cheaply
                # (304) instead of re-downloading the whole page, yet
                # always see the newest deploy.
                self._send(PAGE.replace("__ORIGIN__",
                                        public_origin(self.headers)),
                           "text/html; charset=utf-8",
                           headers={"Cache-Control": "no-cache"})
            elif parsed.path.rstrip("/") == "/api/speak":
                # The voice endpoint exists but only speaks POST;
                # saying so beats a 404 that reads as "no such thing".
                if parsed.path.endswith("/"):
                    self._send({"redirect": "/api/speak"}, status=308,
                               headers={"Location": "/api/speak",
                                        "Cache-Control":
                                            "public, max-age=86400"})
                else:
                    self._send_405("/api/speak")
            else:
                # A person who mistyped a URL gets the dusk page and a
                # way back; agents and curl keep the JSON shape.
                if (not parsed.path.startswith("/api/")
                        and "text/html" in self.headers.get("Accept", "")):
                    self._send(NOT_FOUND_PAGE,
                               "text/html; charset=utf-8", status=404,
                               headers={"Cache-Control": "no-store"})
                else:
                    self._send({"error": "not found"}, status=404)
        except UpstreamBusy as e:
            self._send({"error": str(e),
                        "retry_after_seconds": e.retry_after},
                       status=429,
                       headers={"Retry-After": str(e.retry_after),
                                "Cache-Control": "no-store"})
        except ValueError as e:
            self._send({"error": str(e)}, status=400)
        except Exception as e:
            self._send({"error": str(e)}, status=500)

    def do_POST(self):
        self._guarded(self._post_impl)

    def _post_impl(self):
        # Only /api/today and /api/speak accept POST; anything else is
        # a real 404, not a journal write. Journal always records the
        # agent's home location, never a visitor's.
        post_path = urllib.parse.urlparse(self.path).path
        if post_path.rstrip("/") in ("/api/today", "/api/speak") \
                and post_path.endswith("/"):
            # Same trailing-slash courtesy as GET; 308 preserves the
            # POST method and body on the retry.
            self._drain_request_body(include_post=True)
            _loc = post_path.rstrip("/")
            self._send({"redirect": _loc}, status=308,
                       headers={"Location": _loc,
                                "Cache-Control": "public, max-age=86400"})
            return
        if post_path not in ("/api/today", "/api/speak"):
            # Drain (or close) so an unread body cannot poison the
            # next request on a kept-alive connection.
            self._drain_request_body(include_post=True)
            bare = post_path.rstrip("/") or "/"
            if post_path.endswith("/") and bare != "/" \
                    and bare in self.KNOWN_GET:
                self._send({"redirect": bare}, status=308,
                           headers={"Location": bare,
                                    "Cache-Control":
                                        "public, max-age=86400"})
            elif bare in self.KNOWN_GET:
                # A real page, wrong verb: 405 + Allow, not a 404
                # that tells an agent the briefing does not exist.
                self._send_405(bare)
            else:
                self._send({"error": "not found"}, status=404)
            return
        # The save button sends no body; a declared body is drained
        # (small) or refused (large) BEFORE any forecast or journal
        # write, so the write path can never be used to park a
        # handler on an endless upload. Chunked bodies are not
        # supported by this endpoint at all.
        if self.headers.get("Transfer-Encoding"):
            self.close_connection = True
            self._send({"error": "chunked request bodies not supported"},
                       status=411, headers={"Cache-Control": "no-store"})
            return
        try:
            length = int(self.headers.get("Content-Length") or 0)
        except ValueError:
            length = -1
        if length < 0:
            self.close_connection = True
            self._send({"error": "invalid content-length"}, status=400,
                       headers={"Cache-Control": "no-store"})
            return
        if length > MAX_POST_BODY_BYTES:
            self.close_connection = True
            self._send({"error": "request body too large"}, status=413,
                       headers={"Cache-Control": "no-store"})
            return
        raw = self.rfile.read(length) if length else b""
        if post_path == "/api/today" and raw.strip() not in (b"", b"{}"):
            # POST here means "assess home + save journal" and takes
            # no body. Silently ignoring a body (e.g. an agent POSTing
            # {"lat":…,"lon":…}) answered with the home sky while the
            # caller believed it was theirs — and wrote the journal.
            # Refuse loudly and point at the GET form instead.
            self._send({"error": "POST /api/today takes no body; "
                                 "for another place use GET "
                                 "/api/today?lat=<lat>&lon=<lon>"
                                 "&tz=<IANA tz>"},
                       status=400,
                       headers={"Cache-Control": "no-store"})
            return
        if post_path == "/api/speak":
            try:
                text = json.loads(raw or b"{}").get("text", "")
            except Exception:
                self._send({"error": "body must be a JSON object"},
                           status=400,
                           headers={"Cache-Control": "no-store"})
                return
            try:
                audio, reason = deepgram_speak(text)
            except Exception:
                audio, reason = None, "voice_unavailable"
            if audio:
                self._send(audio, "audio/mpeg",
                           headers={"Cache-Control": "private, no-store",
                                    "X-Voice": "deepgram-aura-2"})
            elif reason == "empty_text":
                self._send({"error": "text is required"},
                           status=400,
                           headers={"Cache-Control": "no-store"})
            elif reason == "rate_limited":
                self._send({"error": "voice is rate-limited — "
                                     "try again in 2 seconds",
                            "retry_after_seconds": 2},
                           status=429,
                           headers={"Retry-After": "2",
                                    "Cache-Control": "no-store"})
            elif reason == "not_authorised":
                self._send({"error": "voice connector not authorised"},
                           status=503,
                           headers={"Cache-Control": "no-store"})
            else:
                self._send({"error": "voice unavailable right now"},
                           status=503,
                           headers={"Cache-Control": "no-store"})
            return
        try:
            result = assess()
            result["journal"] = save_journal(result["today"])
            self._send(public_result(result))
        except UpstreamBusy as e:
            self._send({"error": str(e),
                        "retry_after_seconds": e.retry_after},
                       status=429,
                       headers={"Retry-After": str(e.retry_after),
                                "Cache-Control": "no-store"})
        except Exception as e:
            self._send({"error": str(e)}, status=500)

    def log_message(self, *a):
        pass

class _Server(ThreadingHTTPServer):
    daemon_threads = True        # a stuck handler never blocks shutdown
    request_queue_size = 64      # absorb bursts instead of refusing
    allow_reuse_address = True   # restart after deploy without TIME_WAIT


if __name__ == "__main__":
    threading.Thread(target=daily_agent, daemon=True).start()
    _Server(("0.0.0.0", int(os.environ.get("PORT", "8080"))), H).serve_forever()
