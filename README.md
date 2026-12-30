# Golden Hour Coach 🌇

A personal agent living on a [Fly Sprite](https://fly.io/hackmas/), built for Hack-mas (Dec 26, 2026 – Jan 1, 2027).

**Demo:** https://golden-hour-coach-cariu.sprites.app/

Every day it:

- **Scores the sunset** (0–100) from Open-Meteo layered-cloud, visibility and rain data, with a transparent score breakdown
- **Points your compass** — exact degrees to face, with a live compass dial
- **Plans the ride** — a bike-reachable viewing spot, leave-by time, best-window countdown, clothing/air advice (US AQI + PM2.5 included)
- **Forecasts the week** — 7-day sunset scores, best day highlighted
- **Works anywhere** — visitors can use their own location (rounded to ~1 km in the browser, never stored or journalled) or preset cities; the journal always records the agent's home location
- **Teaches one F1 English commentary phrase** for the ride, with translation, pronunciation, example, and text-to-speech
- **Journals to Box** through a Sprites connector — the Sprite never holds the Box token; the gateway attaches it. The agent runs itself daily at 12:30 local and saves the journal with no human in the loop, and the page shows journal history.

## Run

Stdlib-only Python, no dependencies. Configure your own location via environment:

```sh
HOME_LAT=<lat> HOME_LON=<lon> HOME_TZ=<IANA tz> HOME_TZ_OFFSET=<hours> PORT=8080 python3 app.py
```

Endpoints: `/` dashboard · `/api/today` (GET assess — add `?lat=&lon=&tz=&label=` for a visitor's place, POST assess home + save journal) · `/feed.ics` (subscribable calendar of only GO golden hours, same visitor params; no coordinates in the feed) · `/share.svg` (1200×630 share card for the selected day, `?day=0..6`, same visitor params; no coordinates on the card) · `/api/history` · `/health`

## Box connector

Attach a Box connector in the Fly dashboard and grant it access to this Sprite (by name prefix or labels). The app auto-discovers the gateway via `sprite-env connectors find box`, or set `CONNECTOR_GATEWAY_URL`. Journal entries upload as `golden-hour-YYYY-MM-DD.json`. Without a connector, the journal falls back to local `journal.jsonl`.

## Recent improvements

- Time-budget planner: tell the agent how much time you actually have (20 / 40 / 60 / 90 minutes, door to door) and it re-plans the evening around it — the full trip if it fits, a nearer spot or a shorter viewing window centred on sunset if it does not, and an honest window glance when no ride fits (a poor sky stays a window glance at every budget: more time does not fix a flat sunset). Each budget shows leave-by, viewing window and back-by times, the ⭐ marks the smallest budget that reaches tonight's chosen spot, and the copied plan carries the budget you picked (`time_budget` in `/api/today`)
- Right-now coach: the static plan becomes one live instruction for this exact minute — not yet (pack the kit) → almost time → ride now → settle in → golden hour live → afterglow, don't leave yet → head home with lights on, with a stay-home variant on SKIP evenings and tomorrow's score/leave-by once today is done. It folds in the ride-wind headwind buffer, follows today only (previewing another day says so), and mirrors the next move into the tab title ("🚲 Leave in 25 min · 87/100"), so even a background tab tells you when to move. Minute maths uses the plan's timezone-stamped times, so it is right wherever the visitor is
- Ride-wind coach: wind direction and gusts join the forecast, and the agent works out the along-track wind on each leg — outbound heading is the sunset compass direction, home is its opposite — so it can say "headwind out, tailwind home", add an honest leave-earlier buffer (5–10 min) for a strong outbound headwind, and warn about 40+ km/h gusts for the dark ride back (`ride_wind` in `/api/today`, shown under the spot, in advice when it matters, and in the copied plan)
- Week planner: the agent budgets your evenings across the whole week, not just tonight — all 7 evenings are ranked by a risk-adjusted score (headline score minus half its ± uncertainty, so a steady 72 beats a volatile 78), and it commits to a strategy: a primary evening plus a backup, one big evening, watch-don't-chase, or an honest rest week when nothing earns the ride. Top-3 ranking with GO counts and total round-trip riding time shown (`week_plan` in `/api/today`, included in the copied plan)
- Forecast evolution: the agent no longer presents today's score as a static number — it reads back every journal checkpoint for the day (12:30 self-run, pre-sunset re-check, manual saves), adds the current score, and shows the path as a timeline in the agent's-call card, calling the trend improving / fading / steady / volatile and saying plainly if the GO/MAYBE/SKIP call flipped along the way (`forecast_evolution` in `/api/today`, home location only, included in the copied plan)
- Predicted palette: tonight's sky as five colour stops (zenith → upper → mid → horizon → afterglow) computed from the same forecast — saturation follows the score, mid/high cloud pulls the upper stops fire-cloud pink, low cloud darkens the horizon, haze (poor AQI / low visibility) drags it amber-brown. Swatches under the sky preview with tone names and hex codes, tap to copy for a photo edit or design palette, honestly labelled a prediction (`palette` in `/api/today`, hexes included in the copied plan)
- Subscribe feed: `/feed.ics` is a subscribable calendar (webcal/https, refresh hint 6 h) containing **only** GO golden hours — sunsets scoring 60+ plus dawn-patrol sunrises scoring 60+, each with leave-by start, spot, compass direction, kit, phrase and a 10-minute alarm. MAYBE/SKIP days never clutter your calendar, stable per-date UIDs mean a refreshed forecast updates the event instead of duplicating it, past events drop out, lines are RFC 5545-folded, and no coordinates appear in the feed (the page warns that a visitor subscription URL itself carries their rounded coordinates). `/api/today` reports the week's GO counts as `calendar_feed`
- Dawn patrol: tonight's sunset vs tomorrow's sunrise, scored with the exact same formula from the same 7-day forecast (no extra API call) — the agent weighs both golden hours and calls it: chase tonight, set an alarm for dawn (alarm/leave-by/compass direction included), do both, or sleep through both (`dawn_patrol` + per-day `dawn` in `/api/today`, included in the copied plan)
- Tonight's moon: phase, illumination and days to full/new computed from the 29.53-day lunar cycle (no extra API call), shown under the twilight timeline with a plain verdict for after the afterglow — bright moonlight for the ride home, dark skies for stars, or cloud hiding both — combining illumination with forecast cloud, visibility and whether true night arrives; phase emoji mirror for the southern hemisphere (`moon` in `/api/today`, included in the copied plan)
- Twilight timeline: golden-hour start, sunset, blue-hour end (civil dusk), nautical and astronomical dusk computed from solar geometry for the place's latitude and date — anchored on the forecast sunset, no extra API call, shown as a colour strip under the sun-path arc with the blue-hour length called out (`twilight` in `/api/today`). A phase the sun never reaches (high-latitude summer) is reported as such, never invented
- Tonight elsewhere: one tap scores London, New York, Tokyo and Sydney with the exact same formula and ranks tonight's skies (score bar, GO/MAYBE/SKIP, each city's own local sunset time and date; a city that fails to load is reported, not hidden). Opt-in only — no scan runs until you ask, and the per-place cache keeps repeat scans cheap
- Pack-for-tonight kit list: a packing checklist derived from the same forecast — charged bike lights for the dark ride home, layers by feels-like temperature, waterproofs by rain chance, windbreaker, mask by AQI, reflective vest in poor visibility, mini tripod on a strong sky (`kit` in `/api/today`, essentials first, empty on a stay-home evening). Tick items off as you pack; progress is kept in your browser only, and the copied plan includes the kit
- Installable PWA: add it to your phone's home screen (web app manifest + drawn sunset icon, standalone display) and it opens like an app; a service worker caches only the page shell and icon for offline opening, while forecasts always come from the network so an installed copy never presents a stale score as live (`/manifest.webmanifest`, `/icon.svg`, `/sw.js`)
- Phrase review deck: spaced repetition for the daily F1 phrase — the last three days' phrases resurface under today's quiz for a recall check (say the meaning first, then reveal it; 🔊 to hear it again). Phrases are assigned deterministically by date, so the agent rebuilds past days exactly with nothing stored server-side (`phrase_review` in `/api/today`); miss today's quiz and that phrase is back in tomorrow's deck
- What would change my mind: counterfactuals scored with the exact same formula — if low cloud clears to 20%, the mid/high canvas turns ideal, rain risk drops or visibility improves, tonight's score and GO/MAYBE/SKIP call are recomputed (`what_if` in `/api/today`), and the agent says plainly whether one change flips the call, whether a GO is fragile, or whether no single fix rescues the evening
- Leave-by nudge: one tap sets an opt-in browser notification for the agent's leave-by time (best-window start on a stay-home day), with the score, sunset and compass direction in the nudge — no account or push server, nothing leaves the browser, cancellable with a second tap, and honest about its limit (the tab must stay open; the calendar file covers the closed-tab case). Past moments and blocked permissions get a clear fallback message instead of a silent failure
- Honest confidence + self re-check: every score now carries a confidence level and ± range derived from how much the cloud layers swing in the hours around sunset (`confidence` / `recheck_at` in `/api/today`), and the agent re-checks itself 60 minutes before sunset with a fresh fetch, refreshing that day's Box journal entry (`saved_by: pre-sunset-recheck`) instead of leaving the noon forecast as the final word
- Sunset feedback loop: after sunset, rate the sky you actually saw (0–100 slider) — ratings stay in your browser only, and the agent learns whether its forecast runs optimistic or pessimistic for you, showing a calibrated expectation alongside the raw score; future days can't be rated yet
- Phrase quiz: the daily F1 phrase now hides its translation behind a 3-option meaning check (`phrase_quiz` in `/api/today`, distractors from other phrases, answer slot rotates by day) — answer once per date, instant feedback, running score kept in your browser only, then the translation, note and example are revealed
- Live phone compass: tap "Point my phone" and turn until the green marker meets the gold sunset needle — it reads your heading in the browser (never sent anywhere), tells you to turn left/right by how many degrees, buzzes once when aligned, and falls back gracefully on desktop; week days are now keyboard-focusable too

- Spot chosen by conditions, not the calendar: an exceptional calm clear evening earns the hilltop, a strong score gets the open lakeside horizon, wind/rain/poor air pull back to the nearest sheltered spot, a poor sky keeps the closest option — with the reason shown on the page (`spot.reason` in `/api/today`) and leave-by/plan times adapting to that spot's ride
- Agent memory: the agent reads its own journal back and says how today compares with the last evening it logged, the best evening it remembers, and how many GO evenings it has seen (`memory` in `/api/today`; home location only, visitors are never compared with the home journal)
- Share card: a 1200×630 SVG drawn from the same forecast (gradient saturates with the score, cloud bands track the layers, sun at the compass direction, GO/MAYBE/SKIP pill, phrase) for whichever day is selected — one-tap download, also the page's `og:image`; no coordinates ever appear on it
- Photo coach: tonight's shot list generated from the same forecast — foreground/exposure advice on good evenings, fire-cloud afterglow timing, low-cloud gap watching, rain reflections, wind bracing and haze silhouettes when those apply
- Sky preview: a simulated sunset sky rendered from the forecast — gradient saturates with the score, cloud bands track high/mid/low cover, the sun disc sits at the compass direction and dims behind low cloud, with an honest caption
- The agent's call: a GO / MAYBE / SKIP decision banner with its reasoning (main drag on the score, fire-cloud setup, air quality) and, on a poor day, the better day this week to save the trip for
- Cloud timeline around sunset: hourly low/mid/high cloud bars from 3 hours before to 1 hour after sunset (sunset hour highlighted, rain chance flagged), so the trend behind the score is visible at a glance
- Sun-path arc: sunrise → sunset with the golden-hour segment in gold and a live "now" sun dot, so you can see at a glance how much daylight is left
- One-tap "Add to calendar (.ics)": leave-by → afterglow event with the full plan, compass direction, phrase and a 10-minute reminder, generated in the browser
- Tonight's plan timeline (leave → arrive → golden hour → sunset → head home; a stay-home variant on poor days) with one-tap copy for sharing
- Visitor location + preset cities (London / New York / Tokyo / Sydney), per-place cache, IANA timezones with correct DST offsets; visitor coordinates never reach the journal
- Real trend score (is low cloud clearing into sunset?), not a constant
- Countdown in any visitor timezone: before / during / rolls to tomorrow
- Tap any of the next 7 days to preview its full plan
- Resilient data layer: retry + stale-while-error cache, graceful error UI
- Agent status line (journal entries, last saver, next 12:30 self-run)
- Open Graph / Twitter meta + favicon for link previews
