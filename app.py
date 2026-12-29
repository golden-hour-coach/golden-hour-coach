#!/usr/bin/env python3
"""Golden Hour Coach - personal agent on a Fly Sprite.
Scores today's sunset for my university town, picks a
bike-reachable viewing spot, and teaches one F1 English commentary phrase
for the ride. Uses a Sprites connector (Box) via the gateway to save the
daily journal; falls back to local storage when no connector is configured.
Stdlib only."""
import json, math, os, urllib.request, urllib.parse
from datetime import datetime, timezone, timedelta
from http.server import BaseHTTPRequestHandler, HTTPServer

import os
LAT, LON = float(os.environ.get("HOME_LAT", "0")), float(os.environ.get("HOME_LON", "0"))  # set your own coordinates via env
TZ_OFFSET = float(os.environ.get("HOME_TZ_OFFSET", "0"))
CST = timezone(timedelta(hours=TZ_OFFSET))
SPOTS = [  # generic examples; configure your own spots
    ("Lakeside east shore", "湖东岸", "~30 min ride"),
    ("Riverside park lawn", "河边公园草坪", "~20 min ride"),
    ("Wetland boardwalk", "湿地栈道", "~30 min ride"),
]
PHRASES = [
    ("It's lights out and away we go!", "灯灭，比赛开始！", "lights out = start signal"),
    ("He told his father a white lie.", "他对父亲说了一个善意的谎言。", "white lie = harmless lie"),
    ("Mission accomplished, destiny fulfilled.", "任务达成，宿命圆满。", "destiny fulfilled = fate completed"),
    ("The grandstands now rise for him.", "看台现在为他而起立。", "rise for him = stand to honour him"),
    ("What a gift that was to give.", "那真是一份了不起的礼物。", "what a gift = remarkable present"),
]

def fetch_weather():
    q = urllib.parse.urlencode({
        "latitude": LAT, "longitude": LON, "timezone": os.environ.get("HOME_TZ", "UTC"),
        "hourly": "cloud_cover_low,cloud_cover_mid,cloud_cover_high,visibility,precipitation_probability",
        "daily": "sunset", "forecast_days": 1})
    with urllib.request.urlopen(f"https://api.open-meteo.com/v1/forecast?{q}", timeout=15) as r:
        return json.load(r)

def sunset_azimuth(dt):
    # Approximate solar azimuth at sunset (degrees from north).
    day = dt.timetuple().tm_yday
    decl = math.radians(-23.44 * math.cos(math.radians(360 / 365 * (day + 10))))
    lat = math.radians(LAT)
    cos_az = math.sin(decl) / math.cos(lat)
    return round(360 - math.degrees(math.acos(max(-1, min(1, cos_az)))))

def assess():
    now = datetime.now(CST)
    w = fetch_weather()
    sunset = w["daily"]["sunset"][0]
    hour = int(sunset[11:13])
    h = w["hourly"]
    i = hour  # index into today's hourly arrays
    low, mid, high = h["cloud_cover_low"][i], h["cloud_cover_mid"][i], h["cloud_cover_high"][i]
    vis = (h["visibility"][i] or 0) / 1000
    rain = h["precipitation_probability"][i] or 0
    mh = max(mid, high)
    score = 0
    score += 35 if 25 <= mh <= 65 else max(0, 35 - abs(mh - 45) // 2)
    score += 25 if low <= 20 else max(0, 25 - (low - 20) // 3)
    score += 20 if rain < 20 else max(0, 20 - rain // 5)
    score += 15 if vis >= 15 else max(0, int(vis))
    score += 5
    if low >= 80 or rain >= 80:
        score = min(score, 39)
    score = max(0, min(100, score))
    az = sunset_azimuth(now)
    phrase = PHRASES[now.timetuple().tm_yday % len(PHRASES)]
    return {
        "date": now.strftime("%Y-%m-%d"), "sunset": sunset[11:16],
        "compass_degrees": az, "score": score,
        "verdict": "worth the trip" if score >= 80 else "worth a look" if score >= 60 else "only if passing by" if score >= 40 else "stay home",
        "clouds": {"low": low, "mid": mid, "high": high},
        "visibility_km": round(vis, 1), "rain_probability": rain,
        "spot": SPOTS[now.timetuple().tm_yday % len(SPOTS)],
        "phrase": {"en": phrase[0], "zh": phrase[1], "note": phrase[2]},
    }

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
    import uuid, urllib.error
    boundary = uuid.uuid4().hex
    attrs = json.dumps({"name": name, "parent": {"id": "0"}})
    body = (f"--{boundary}\r\nContent-Disposition: form-data; name=\"attributes\"\r\n\r\n{attrs}\r\n"
            f"--{boundary}\r\nContent-Disposition: form-data; name=\"file\"; filename=\"{name}\"\r\n"
            f"Content-Type: application/json\r\n\r\n").encode() + content + f"\r\n--{boundary}--\r\n".encode()
    req = urllib.request.Request(gw + "/upload/files/content", data=body, method="POST",
        headers={"Content-Type": f"multipart/form-data; boundary={boundary}"})
    try:
        with urllib.request.urlopen(req, timeout=30) as r:
            return r.status, json.load(r)
    except urllib.error.HTTPError as e:
        payload = e.read().decode(errors="replace")
        if e.code == 409:  # same name exists: upload a new version
            fid = json.loads(payload)["context_info"]["conflicts"]["id"]
            req2 = urllib.request.Request(gw + f"/upload/files/{fid}/content", data=body, method="POST",
                headers={"Content-Type": f"multipart/form-data; boundary={boundary}"})
            with urllib.request.urlopen(req2, timeout=30) as r:
                return r.status, json.load(r)
        raise RuntimeError(f"Box upload HTTP {e.code}: {payload[:300]}")

def save_journal(entry):
    """Save via Sprites connector gateway (Box). The Sprite never holds
    the Box token; the gateway attaches it."""
    gw = _gateway()
    if gw:
        name = f"golden-hour-{entry['date']}.json"
        status, resp = _box_upload(gw, name, json.dumps(entry, ensure_ascii=False, indent=2).encode())
        return {"saved_via": "box-connector", "status": status, "file": name}
    path = os.path.join(os.path.dirname(__file__), "journal.jsonl")
    with open(path, "a", encoding="utf-8") as f:
        f.write(json.dumps(entry, ensure_ascii=False) + "\n")
    return {"saved_via": "local", "path": "journal.jsonl"}

PAGE = """<!doctype html><meta charset=utf-8><title>Golden Hour Coach</title>
<style>body{font-family:system-ui;background:linear-gradient(180deg,#1b1035,#7a2e5a,#e8875a);color:#fff;min-height:100vh;margin:0;display:grid;place-items:center}
.card{background:rgba(255,255,255,.14);backdrop-filter:blur(18px);border:1px solid rgba(255,255,255,.35);border-radius:28px;padding:36px;max-width:560px;margin:20px}
h1{margin:0 0 4px}.score{font-size:72px;font-weight:800}.muted{opacity:.85}</style>
<div class=card><h1>🌇 Golden Hour Coach</h1>
<p class=muted>A personal sunset + cycling + F1-English agent, living on a Fly Sprite.</p>
<div class=score id=s>…</div><p id=v></p><p id=d></p><p id=p></p>
<button onclick="go()">Score today & save journal</button><p class=muted id=o></p></div>
<script>async function go(){let r=await fetch('/api/today',{method:'POST'});let j=await r.json();
s.textContent=j.score+'/100';v.textContent=j.verdict+' · sunset '+j.sunset+' · compass '+j.compass_degrees+'°';
d.textContent='📍 '+j.spot[1]+' ('+j.spot[2]+')';
p.textContent='🏎️ '+j.phrase.en+' — '+j.phrase.zh;
o.textContent='journal: '+j.journal.saved_via}go()</script>"""

class H(BaseHTTPRequestHandler):
    def do_GET(self):
        if self.path == "/health":
            body, ct = b'{"ok":true}', "application/json"
        else:
            body, ct = PAGE.encode(), "text/html; charset=utf-8"
        self.send_response(200); self.send_header("Content-Type", ct)
        self.send_header("Content-Length", str(len(body))); self.end_headers()
        self.wfile.write(body)
    def do_POST(self):
        entry = assess()
        entry["journal"] = save_journal(entry)
        body = json.dumps(entry, ensure_ascii=False).encode()
        self.send_response(200); self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body))); self.end_headers()
        self.wfile.write(body)
    def log_message(self, *a): pass

if __name__ == "__main__":
    HTTPServer(("0.0.0.0", int(os.environ.get("PORT", "8080"))), H).serve_forever()
