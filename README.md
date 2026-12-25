# Tree ID

A small web app that identifies a tree from photos. It asks two services,
[Pl@ntNet](https://plantnet.org/) and [FlorID](https://florid.ch/), and combines
their answers. The best match comes first, with its confidence, pictures, height and
how to recognise it. Swipe for up to four other candidates, or compare any two trees side by side.
Every tree is saved in a library on the device, where you can also keep favourites and playlists of trees and camellias. There's a guide to 650 trees and large
shrubs, from Swiss woods to the tropics, and a quiz to learn them. A section on camellias shows all 23,900 varieties of the international register by colour and flower form,
with their origin, family and care, and 114 wild species. It finds names that are spelled wrong, and has its own quiz on varieties and flower forms.
In English and Italian.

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

Each device may ask Pl@ntNet 100 times a day (`DEVICE_LIMIT`). All devices that signed in
during the last 7 days share one such limit, so signing in again and again gives nobody
more. After that only FlorID answers, for 100 more photos. If the access code leaks, change
`ACCESS_CODE`: that signs out every device.

## Change it

Edit the files in `src/`, then run `python build.py`. It writes `tree_app.py`.

| File | What it holds |
|---|---|
| `src/server.py` | Requests, combining the answers, access code, updates |
| `src/page.html` | The app itself |
| `src/texts.js` | Its texts in both languages |
| `src/trees.txt` | The field guide: height, origin, leaves, trunk and fruits of 650 trees |
| `src/pictures.txt` | The pictures of the guide, chosen by hand from Wikimedia Commons |
| `src/camellias.txt` | The camellias that come with the app, with their pictures |
| `src/species.txt` | The wild species of camellia, with their pictures |
| `src/camellia.js` | The camellia pages |
| `src/camfacts.js` | Reads breeder, parents, growth and more out of the register's descriptions |
| `src/lists.js` | Favourites and playlists |
| `src/login.html` | The access code page |

The limits that decide when a result counts as certain are at the top of `src/server.py`.
Each service counts by how much it recognised in the photo, so one that saw nearly nothing
can't pull down the other.

The server fetches the main pictures of the guide from Wikimedia once, slowly, and keeps a
copy of them. With the `/data` folder of the Compose file they stay there after a restart, roughly 500 MB in all once everything is there, along
with the register and the camellia photographs. Without it, the copy is temporary, only as big as the container's memory allows. It also fetches the others for a phone that Wikimedia refuses, which is common
on mobile networks.

Photographs of camellias without a free picture come from the International Camellia Register, with
the photographer's name and a link. They belong to the people who took them and are not in this repository. The server
keeps small copies for the few people who have its access code. About 1,300 addresses are in the register's
file already, the others and all names are looked up on its website, one visit every 5.5 seconds, as its robots.txt asks. One round through all
varieties takes about a day and a half and is repeated after half a year. Those that someone looks at come first, then China and Japan, which have most of the photographs.
This is meant for private use: don't open the app to the public, and ask the register before you use its photographs in any other way.

The library, the playlists and the quiz progress stay on each device.

## Credits

- The image-based plant species identification service used is based on the
  Pl@ntNet recognition API, regularly updated and accessible through
  https://my.plantnet.org/
- FlorID by WSL and InfoFlora
- Camellias: Wang Y. et al. 2020, [The Dataset of Camellia Cultivar Names in the World](https://doi.org/10.5281/zenodo.4305197),
  CC BY 4.0, from the [International Camellia Register](https://camellia.iflora.cn/). The server downloads it once.
- Wild species: facts from Min T. L. & Bartholomew B. 2007, Camellia, in the [Flora of China 12](https://www.iplant.cn/foc/pdf/Camellia.pdf). Photographs
  from Wikimedia Commons and [iNaturalist](https://www.inaturalist.org/), some of them for non-commercial use only, with author and licence under each.
  Colour, form and size are read out of its descriptions by the app. Which varieties grow in Locarno comes
  from the leaflet of its Camellia Park. Photographs shown from the register's website belong to the people named under them
- Pictures from Pl@ntNet and Wikimedia Commons, descriptions from Wikipedia, names
  from GBIF

The field guide was written from general knowledge and not checked against a flora.
Corrections are welcome. The confidence is an estimate made from both services' scores.

Never eat anything based on a result of this app.

MIT licence
