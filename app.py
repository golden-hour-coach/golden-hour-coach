#!/usr/bin/env python3
"""Golden Hour Coach — a personal agent living on a Fly Sprite.

Every day it scores the sunset from layered-cloud data, gives the compass
direction to face and a bike-reachable viewing spot, checks air quality,
teaches one F1 English commentary phrase for the ride, and saves the daily
journal to Box through a Sprites connector — so the Sprite never holds the
Box token. Configure your own coordinates via HOME_LAT / HOME_LON /
HOME_TZ / HOME_TZ_OFFSET environment variables. Stdlib only.
"""
import json, math, os, threading, time, urllib.request, urllib.parse, urllib.error
from datetime import datetime, timezone, timedelta, date
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

LAT = float(os.environ.get("HOME_LAT", "0"))
LON = float(os.environ.get("HOME_LON", "0"))
TZ_NAME = os.environ.get("HOME_TZ", "UTC")
TZ = timezone(timedelta(hours=float(os.environ.get("HOME_TZ_OFFSET", "0"))))
BASE = os.path.dirname(os.path.abspath(__file__))
JOURNAL = os.path.join(BASE, "journal.jsonl")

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

_cache = {"at": 0, "data": None}
_lock = threading.Lock()

def _get(url):
    with urllib.request.urlopen(url, timeout=20) as r:
        return json.load(r)

def fetch_all():
    with _lock:
        if _cache["data"] and time.time() - _cache["at"] < 1800:
            return _cache["data"]
        try:
            return _fetch_fresh()
        except Exception:
            if _cache["data"]:  # stale-while-error: keep serving last good data
                return _cache["data"]
            raise

def _fetch_fresh():
        for attempt in range(2):
            try:
                return _fetch_once()
            except Exception:
                if attempt:
                    raise
                time.sleep(2)

def _fetch_once():
    q = urllib.parse.urlencode({
        "latitude": LAT, "longitude": LON, "timezone": TZ_NAME,
        "hourly": "cloud_cover_low,cloud_cover_mid,cloud_cover_high,visibility,"
                  "precipitation_probability,temperature_2m,apparent_temperature,wind_speed_10m",
        "daily": "sunset,sunrise", "forecast_days": 7})
    w = _get(f"https://api.open-meteo.com/v1/forecast?{q}")
    aqi = {}
    try:
        q2 = urllib.parse.urlencode({
            "latitude": LAT, "longitude": LON, "timezone": TZ_NAME,
            "hourly": "us_aqi,pm2_5", "forecast_days": 7})
        a = _get(f"https://air-quality-api.open-meteo.com/v1/air-quality?{q2}")
        aqi = {t: (a["hourly"]["us_aqi"][i], a["hourly"]["pm2_5"][i])
               for i, t in enumerate(a["hourly"]["time"])}
    except Exception:
        pass
    data = (w, aqi)
    _cache.update(at=time.time(), data=data)
    return data

def sunset_azimuth(d):
    decl = math.radians(-23.44 * math.cos(math.radians(360 / 365 * (d.timetuple().tm_yday + 10))))
    cos_az = math.sin(decl) / max(0.2, math.cos(math.radians(LAT)))
    return round(360 - math.degrees(math.acos(max(-1, min(1, cos_az)))))

COMPASS8 = ["N", "NE", "E", "SE", "S", "SW", "W", "NW"]
COMPASS8_ZH = ["北", "东北", "东", "东南", "南", "西南", "西", "西北"]

def score_day(w, aqi, di):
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
    mh = max(mid, high)
    parts = {
        "mid_high_cloud": 35 if 25 <= mh <= 65 else max(0, 35 - abs(mh - 45) // 2),
        "low_cloud": 25 if low <= 20 else max(0, 25 - (low - 20) // 3),
        "clear_west": 20 if rain < 20 else max(0, 20 - rain // 5),
        "visibility": 15 if vis >= 15 else max(0, int(vis)),
        # trend: is low cloud clearing into sunset? (was low_before 2h earlier)
        "trend": max(0, min(5, round(2.5 + (low_before - low) / 20))),
    }
    score = sum(parts.values())
    if low >= 80 or rain >= 80:
        score = min(score, 39)
    score = max(0, min(100, score))
    d = date.fromisoformat(day)
    az = sunset_azimuth(d)
    spot = SPOTS[d.timetuple().tm_yday % len(SPOTS)]
    phrase = PHRASES[d.timetuple().tm_yday % len(PHRASES)]
    a = aqi.get(f"{day}T{hour:02d}:00", (None, None))
    sunset_dt = datetime.fromisoformat(sunset).replace(tzinfo=TZ)
    best_start = sunset_dt - timedelta(minutes=17)
    best_end = sunset_dt + timedelta(minutes=18)
    leave = best_start - timedelta(minutes=spot[2] + 10)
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
        "visibility_km": round(vis, 1), "rain_probability": rain,
        "feels_like_c": round(temp) if temp is not None else None,
        "wind_kmh": round(wind),
        "us_aqi": a[0], "pm2_5": a[1],
        "aqi_label": (None if a[0] is None else "good" if a[0] <= 50 else "moderate" if a[0] <= 100
                      else "unhealthy for sensitive groups" if a[0] <= 150 else "unhealthy"),
        "best_window": f"{best_start:%H:%M}–{best_end:%H:%M}",
        "best_start_iso": best_start.isoformat(), "best_end_iso": best_end.isoformat(),
        "leave_by": f"{leave:%H:%M}",
        "spot": {"name": spot[0], "name_zh": spot[1], "ride_minutes": spot[2]},
        "phrase": {"en": phrase[0], "zh": phrase[1], "note": phrase[2],
                   "pronunciation": phrase[3], "example": phrase[4]},
    }

def advice(t):
    out = []
    if t["score"] >= 60:
        out.append(f"Leave by {t['leave_by']} for {t['spot']['name']} ({t['spot']['ride_minutes']} min ride), face {t['compass_degrees']}° {t['compass']}.")
    elif t["score"] >= 40:
        out.append("Only worth it if you're already out — face "
                   f"{t['compass_degrees']}° {t['compass']} around {t['sunset']}.")
    else:
        out.append("Skip the trip today; save the ride for a better sky.")
    if t["us_aqi"] is not None and t["us_aqi"] > 100:
        out.append(f"Air is {t['aqi_label']} (US AQI {t['us_aqi']}) — keep the ride easy.")
    if t["rain_probability"] >= 20:
        out.append(f"Rain chance {t['rain_probability']}% — pack a light jacket.")
    if t["feels_like_c"] is not None:
        out.append("Dress warm, feels like %d°C." % t["feels_like_c"] if t["feels_like_c"] < 8
                   else "Feels like %d°C — a light layer is enough." % t["feels_like_c"]
                   if t["feels_like_c"] < 20 else "Feels like %d°C — bring water." % t["feels_like_c"])
    if t["wind_kmh"] >= 25:
        out.append(f"Windy ({t['wind_kmh']} km/h) — allow extra time cycling back.")
    return out

def assess():
    w, aqi = fetch_all()
    days = [score_day(w, aqi, di) for di in range(len(w["daily"]["sunset"]))]
    today = days[0]
    for d in days:
        d["advice"] = advice(d)
    best = max(days, key=lambda d: d["score"])
    return {"today": today, "week": days,
            "best_day": {"date": best["date"], "score": best["score"]},
            "generated_at": datetime.now(TZ).isoformat(timespec="seconds"),
            "data_age_minutes": round((time.time() - _cache["at"]) / 60) if _cache["at"] else 0,
            "agent": "Golden Hour Coach on a Fly Sprite"}

# ---- Box journal via Sprites connector gateway (Sprite never holds token) ----
def _gateway():
    gw = os.environ.get("CONNECTOR_GATEWAY_URL", "").rstrip("/")
    if gw:
        return gw
    try:
        import subprocess
        out = subprocess.run(["/.sprite/bin/sprite-env", "connectors", "find", "box"],
                             capture_output=True, text=True, timeout=15).stdout
        return json.loads(out)["connector"]["gateway_base_url"].rstrip("/")
    except Exception:
        return ""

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
    entry = dict(entry, saved_by=source,
                 saved_at=datetime.now(TZ).isoformat(timespec="seconds"))
    with open(JOURNAL, "a", encoding="utf-8") as f:
        f.write(json.dumps(entry, ensure_ascii=False) + "\n")
    gw = _gateway()
    if gw:
        name = f"golden-hour-{entry['date']}.json"
        status = _box_upload(gw, name, json.dumps(entry, ensure_ascii=False, indent=2).encode())
        return {"saved_via": "box-connector", "status": status, "file": name}
    return {"saved_via": "local"}

def history(limit=14):
    rows = []
    try:
        with open(JOURNAL, encoding="utf-8") as f:
            for line in f:
                try:
                    rows.append(json.loads(line))
                except Exception:
                    pass
    except FileNotFoundError:
        pass
    seen = {}
    for r in rows:  # last entry per date wins
        seen[r.get("date")] = r
    return [seen[k] for k in sorted(seen)[-limit:]][::-1]

def box_files():
    gw = _gateway()
    if not gw:
        return []
    try:
        data = _get(gw + "/2.0/folders/0/items?fields=name,modified_at,size&limit=100")
        return [e["name"] for e in data.get("entries", [])
                if e.get("name", "").startswith("golden-hour-")]
    except Exception:
        return []

def daily_agent():
    """The agent's daily routine: at 12:30 local, score the sunset and
    journal it to Box — no human in the loop."""
    while True:
        try:
            now = datetime.now(TZ)
            done = {r.get("date") for r in history(30) if r.get("saved_by") == "daily-agent"}
            if now.hour * 60 + now.minute >= 12 * 60 + 30 and now.strftime("%Y-%m-%d") not in done:
                save_journal(assess()["today"], source="daily-agent")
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
<meta name="twitter:card" content="summary">
<meta name="theme-color" content="#8a2a5b">
<link rel="icon" href="data:image/svg+xml,<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 100 100'><text y='.9em' font-size='90'>🌇</text></svg>">
<style>
*{box-sizing:border-box}body{font-family:system-ui,-apple-system,sans-serif;color:#fff;margin:0;min-height:100vh;
background:linear-gradient(180deg,#160a2e 0%,#3b1454 34%,#8a2a5b 58%,#e0653a 80%,#f7b733 100%);background-attachment:fixed}
.wrap{max-width:880px;margin:0 auto;padding:28px 18px 48px}
h1{margin:0;font-size:34px;letter-spacing:.3px}.sub{opacity:.88;margin:6px 0 22px}
.card{background:rgba(255,255,255,.13);backdrop-filter:blur(16px);border:1px solid rgba(255,255,255,.32);
border-radius:24px;padding:22px;margin:16px 0;box-shadow:0 12px 40px rgba(0,0,0,.25)}
.hero{display:grid;grid-template-columns:190px 1fr 150px;gap:18px;align-items:center}
@media(max-width:640px){.hero{grid-template-columns:1fr;text-align:center}}
.gauge{position:relative;width:180px;height:180px;margin:auto}
.gauge svg{transform:rotate(-90deg)}
.gauge .num{position:absolute;inset:0;display:grid;place-items:center;font-size:52px;font-weight:800}
.gauge .num small{font-size:16px;opacity:.8}
.verdict{font-size:26px;font-weight:700}.muted{opacity:.85}
.big{font-size:20px;font-weight:650}
.count{font-size:30px;font-weight:800;font-variant-numeric:tabular-nums}
.grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr));gap:12px}
.stat{background:rgba(0,0,0,.18);border-radius:16px;padding:14px}
.stat b{display:block;font-size:22px;margin-top:2px}
.bar{height:9px;background:rgba(255,255,255,.22);border-radius:99px;overflow:hidden;margin:6px 0 12px}
.bar i{display:block;height:100%;background:linear-gradient(90deg,#ffd166,#ff7b54);border-radius:99px}
.week{display:grid;grid-template-columns:repeat(auto-fit,minmax(104px,1fr));gap:10px}
.day{background:rgba(0,0,0,.18);border-radius:16px;padding:12px;text-align:center}
.day.best{outline:2px solid #ffd166}.day{cursor:pointer}.day.sel{background:rgba(255,209,102,.35)}.day b{font-size:26px;display:block}
button{background:#fff;color:#7a2e5a;border:0;border-radius:99px;padding:11px 20px;font-weight:750;cursor:pointer;font-size:15px}
button:hover{transform:translateY(-1px)}
.phrase{font-size:23px;font-weight:700;line-height:1.35}
ul{margin:8px 0;padding-left:20px;line-height:1.65}
a{color:#ffe3a3}.hist{font-size:14px;line-height:1.9}
.sun{animation:float 5s ease-in-out infinite;display:inline-block}
@keyframes float{50%{transform:translateY(-6px)}}
</style>
<div class="wrap">
<h1><span class="sun">🌇</span> Golden Hour Coach</h1>
<p class="sub">A personal agent living on a Fly Sprite — scores today's sunset, points your compass,
plans the ride, teaches one F1 phrase, and journals it all to Box via a Sprites connector.</p>

<div class="card hero">
 <div class="gauge"><svg width="180" height="180">
  <circle cx="90" cy="90" r="78" fill="none" stroke="rgba(255,255,255,.25)" stroke-width="14"/>
  <circle id="arc" cx="90" cy="90" r="78" fill="none" stroke="#ffd166" stroke-width="14"
   stroke-linecap="round" stroke-dasharray="490" stroke-dashoffset="490"/></svg>
  <div class="num"><span id="score">…</span></div></div>
 <div><div class="verdict" id="verdict"></div><p class="muted" id="meta"></p>
  <p class="big" id="spot"></p><ul id="advice"></ul></div>
 <div style="text-align:center">
  <svg width="140" height="140" viewBox="0 0 140 140">
   <circle cx="70" cy="70" r="64" fill="rgba(0,0,0,.18)" stroke="rgba(255,255,255,.4)"/>
   <text x="70" y="22" fill="#fff" text-anchor="middle" font-weight="700">N</text>
   <text x="70" y="128" fill="#fff" text-anchor="middle">S</text>
   <text x="122" y="75" fill="#fff" text-anchor="middle">E</text>
   <text x="18" y="75" fill="#fff" text-anchor="middle">W</text>
   <g id="needle"><polygon points="70,16 78,70 62,70" fill="#ffd166"/>
   <polygon points="70,124 78,70 62,70" fill="rgba(255,255,255,.45)"/></g>
   <circle cx="70" cy="70" r="6" fill="#fff"/></svg>
  <div class="muted" id="compass"></div></div>
</div>

<div class="card"><div class="muted">Best window countdown</div>
<div class="count" id="count">…</div><div class="muted" id="window"></div></div>

<div class="grid" id="stats"></div>

<div class="card"><h3>☁️ Why this score</h3><div id="parts"></div></div>

<div class="card"><h3>📅 Next 7 days <span class="muted" style="font-size:13px">— tap a day to preview it</span></h3><div class="week" id="week"></div></div>

<div class="card"><h3>🏎️ F1 phrase for the ride</h3>
<p class="phrase" id="phrase"></p><p class="muted" id="phrase2"></p>
<button onclick="speak()">🔊 Hear it</button></div>

<div class="card"><h3>📓 Agent journal (Box connector)</h3>
<p class="muted">The agent runs itself daily at 12:30 and saves the journal to Box —
the Sprite never holds the Box token.</p>
<div class="hist" id="hist">…</div>
<p><button onclick="save()">Score now &amp; save journal</button> <span class="muted" id="saved"></span></p></div>

<p class="muted">Data: Open-Meteo layered cloud + air quality · Built for Fly.io Hack-mas ·
<a href="https://github.com/golden-hour-coach/golden-hour-coach">source</a></p>
</div>
<script>
let T=null,WEEK=[],BEST=null;
const $=id=>document.getElementById(id);
function stat(k,v){return `<div class="stat"><span class="muted">${k}</span><b>${v}</b></div>`}
function render(d){ T=d;
 $('score').innerHTML=T.score+'<small>/100</small>';
 $('arc').style.transition='stroke-dashoffset 1.2s';
 $('arc').style.strokeDashoffset=490*(1-T.score/100);
 $('verdict').textContent=T.verdict+' · '+T.verdict_zh;
 $('meta').textContent=`Sunset ${T.sunset} · sunrise ${T.sunrise} · fire-cloud chance ${T.fire_cloud} · leave by ${T.leave_by}`;
 $('spot').textContent=`📍 ${T.spot.name} ${T.spot.name_zh} · ${T.spot.ride_minutes} min ride`;
 $('advice').innerHTML=T.advice.map(a=>`<li>${a}</li>`).join('');
 $('needle').setAttribute('transform',`rotate(${T.compass_degrees} 70 70)`);
 $('compass').textContent=`face ${T.compass_degrees}° ${T.compass} ${T.compass_zh}`;
 $('window').textContent=`Best window ${T.best_window} · sunset ${T.sunset}`;
 $('stats').innerHTML=
  stat('☁️ Low / mid / high cloud',`${T.clouds.low}% / ${T.clouds.mid}% / ${T.clouds.high}%`)+
  stat('👀 Visibility',T.visibility_km+' km')+
  stat('🌧️ Rain chance',T.rain_probability+'%')+
  stat('🍃 US AQI',T.us_aqi==null?'—':T.us_aqi+' · '+T.aqi_label)+
  stat('🌡️ Feels like',(T.feels_like_c??'—')+'°C')+
  stat('💨 Wind',T.wind_kmh+' km/h');
 const labels={mid_high_cloud:'Mid/high cloud canvas (35)',low_cloud:'Low cloud clear (25)',
  clear_west:'Clear west (20)',visibility:'Visibility (15)',trend:'Trend (5)'};
 const max={mid_high_cloud:35,low_cloud:25,clear_west:20,visibility:15,trend:5};
 $('parts').innerHTML=Object.keys(labels).map(k=>
  `<div>${labels[k]} — <b>${T.score_parts[k]}</b></div>
   <div class="bar"><i style="width:${100*T.score_parts[k]/max[k]}%"></i></div>`).join('');
 $('week').innerHTML=WEEK.map((w,i)=>
  `<div class="day ${w.date===BEST.date?'best':''} ${w.date===T.date?'sel':''}" onclick="render(WEEK[${i}])">${w.date.slice(5)}<b>${w.score}</b>
   🌇 ${w.sunset}<br><span class="muted">${w.verdict}</span></div>`).join('');
 $('phrase').textContent=T.phrase.en;
 $('phrase2').textContent=`${T.phrase.zh} · ${T.phrase.pronunciation} · ${T.phrase.note} · e.g. “${T.phrase.example}”`;
 tick();
}
async function load(){
 try{
  const j=await (await fetch('/api/today')).json();
  if(j.error) throw new Error(j.error);
  WEEK=j.week; BEST=j.best_day; render(j.today); hist();
  setInterval(tick,1000);
 }catch(e){
  $('verdict').textContent='⚠️ Weather data is taking a break';
  $('meta').innerHTML='The agent will retry automatically. <button onclick="load()">Retry now</button>';
 }
}
function tick(){
 if(!T)return;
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
 const j=await (await fetch('/api/history')).json();
 if(j.agent) $('hist').innerHTML=`<span class="muted">🤖 Agent status: ${j.agent.entries} journal entries · last saved by ${j.agent.last_saved_by||'—'} · next self-run ${j.agent.next_run.replace('T',' ')}</span><br>`;
 else $('hist').innerHTML='';
 $('hist').innerHTML+=(j.history.length?j.history.map(r=>
  `${r.date} · <b>${r.score}/100</b> ${r.verdict} · sunset ${r.sunset} · saved by ${r.saved_by||'manual'}`).join('<br>')
  :'No entries yet.')+(j.box_files.length?`<br><span class="muted">In Box: ${j.box_files.join(', ')}</span>`:'');
}
async function save(){
 $('saved').textContent='saving…';
 const j=await (await fetch('/api/today',{method:'POST'})).json();
 $('saved').textContent='journal: '+j.journal.saved_via; hist();
}
function speak(){const u=new SpeechSynthesisUtterance(T.phrase.en);u.lang='en-GB';speechSynthesis.speak(u)}
load();
</script></html>"""

class H(BaseHTTPRequestHandler):
    def _send(self, body, ct="application/json"):
        if isinstance(body, (dict, list)):
            body = json.dumps(body, ensure_ascii=False).encode()
        elif isinstance(body, str):
            body = body.encode()
        self.send_response(200)
        self.send_header("Content-Type", ct)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        try:
            if self.path == "/health":
                self._send({"ok": True})
            elif self.path == "/api/today":
                self._send(assess())
            elif self.path == "/api/history":
                now = datetime.now(TZ)
                nxt = now.replace(hour=12, minute=30, second=0, microsecond=0)
                if nxt <= now:
                    nxt += timedelta(days=1)
                hist = history()
                self._send({"history": hist, "box_files": box_files(),
                            "agent": {"next_run": nxt.isoformat(timespec="minutes"),
                                      "last_saved_by": hist[0].get("saved_by") if hist else None,
                                      "entries": len(hist)}})
            else:
                self._send(PAGE, "text/html; charset=utf-8")
        except Exception as e:
            self._send({"error": str(e)})

    def do_POST(self):
        try:
            result = assess()
            result["journal"] = save_journal(result["today"])
            self._send(result)
        except Exception as e:
            self._send({"error": str(e)})

    def log_message(self, *a):
        pass

if __name__ == "__main__":
    threading.Thread(target=daily_agent, daemon=True).start()
    ThreadingHTTPServer(("0.0.0.0", int(os.environ.get("PORT", "8080"))), H).serve_forever()
