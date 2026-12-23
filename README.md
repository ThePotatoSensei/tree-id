# Tree ID

A small web app that identifies a tree from photos. It asks two services,
[Pl@ntNet](https://plantnet.org/) and [FlorID](https://florid.ch/), and combines
their answers. When they don't agree, it shows the candidates side by side with
pictures of the whole tree, trunk, leaves and fruits. In English and Italian.

It works best with a close-up of one leaf.

## Run it on a PC

You need Python 3.10 or newer and a free [Pl@ntNet API key](https://my.plantnet.org/).

```
python -m pip install truststore      # Windows and Mac only
python tree_app.py
```

The first start asks for the key and saves it in `settings.json`.
Keep that file private.

## Run it on a server

`server/tree-id.yaml` is a Docker Compose file made for TrueNAS. It publishes only
this app through Tailscale Funnel and protects it with an access code.

1. Make a folder with `app/tree_app.py`, `app/settings.json` and `funnel/funnel.json`.
2. Fill in the auth key, access code and folder path in the Compose file.
3. Start it.

The server looks for a new `tree_app.py` on the `main` branch every 10 minutes. It
checks each new version, and goes back to the last working one if it fails.
**Whatever is on `main` runs on the server.**

## Change it

Edit the files in `src/`, then run `python build.py`. It writes `tree_app.py`.

| File | What it holds |
|---|---|
| `src/server.py` | Requests, combining the answers, access code, updates |
| `src/page.html` | The app itself, with its texts in both languages |
| `src/login.html` | The access code page |

The limits that decide when a result counts as certain are at the top of `src/server.py`.

## Credits

- The image-based plant species identification service used is based on the
  Pl@ntNet recognition API, regularly updated and accessible through
  https://my.plantnet.org/
- FlorID by WSL and InfoFlora
- Pictures from Pl@ntNet and Wikimedia Commons, descriptions from Wikipedia, names
  from GBIF

Never eat anything based on a result of this app.

MIT licence
