# Golden Hour Coach

A personal agent living on a Fly Sprite: every day it scores the sunset
from layered-cloud data, gives the iPhone-compass direction and a
bike-reachable viewing spot, and teaches one F1 English commentary phrase
for the ride. The daily journal is saved to Box through a Sprites
connector gateway, so the Sprite never holds the Box token.

Built for Fly.io Hack-mas (Dec 26, 2026 – Jan 1, 2027).

## Demo
https://golden-hour-coach-cariu.sprites.app/

## Run
`python3 app.py` (PORT env, default 8080). Stdlib only, no dependencies.
Configure your own location via `HOME_LAT`, `HOME_LON`, `HOME_TZ`,
`HOME_TZ_OFFSET` environment variables.

## Box connector
Attach a Box connector in the Fly dashboard and grant it access to this
Sprite (by name prefix or labels). The app auto-discovers the gateway via
`sprite-env connectors find box`, or set
`CONNECTOR_GATEWAY_URL=http://sprite.internal/v1/gateway/box/<connection_id>`.
Journal entries upload as `golden-hour-YYYY-MM-DD.json` via
`POST /upload/files/content`. Without a connector, the journal falls back
to local `journal.jsonl`.
