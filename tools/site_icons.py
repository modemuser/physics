#!/usr/bin/env python3
"""Make the site's two images in headless Chrome, from the built site: tools/site_assets/og-image.png (the one
preview card, 1200 x 630: the hypercube page's own canvas in the dark theme beside the title) and
tools/site_assets/apple-touch-icon.png (180 x 180: the favicon's mark, dark on the page's paper).

Run once after a change of the title, the hypercube's figure or the favicon; the build copies the two files
(tools/site_meta.py). They are kept in the repository so that a build needs no browser.

    python tools/site_icons.py [--site site]
"""
from __future__ import annotations

import argparse
import base64
import html
import json
import os
import sys
import time

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from site_common import SITE_BASE_URL, SITE_SUBTITLE, SITE_TITLE  # noqa: E402
from site_meta import ASSETS, FAVICON_SVG, OG_SIZE  # noqa: E402

CARD = """<!DOCTYPE html><html><head><meta charset='utf-8'><style>
@font-face { font-family: 'LM'; src: url('fonts/lmroman10-regular.woff2') format('woff2'); }
html, body { margin: 0; width: %(w)dpx; height: %(h)dpx; overflow: hidden; background: #141518; }
.card { display: grid; grid-template-columns: 560px 640px; width: %(w)dpx; height: %(h)dpx; }
.txt { padding: 64px 20px 56px 64px; display: flex; flex-direction: column; color: #e7e7e4; }
h1 { font: 400 46px/1.12 'LM', Georgia, serif; margin: 0 0 22px; letter-spacing: -0.2px; }
p { font: 400 25px/1.35 'LM', Georgia, serif; color: #b9bcc4; margin: 0; }
.url { margin-top: auto; font: 500 22px/1 -apple-system, 'Helvetica Neue', Arial, sans-serif; color: #7db0f2; }
.pic { display: flex; align-items: center; justify-content: center; }
.pic img { width: 600px; height: 590px; object-fit: contain; }
</style></head><body><div class='card'><div class='txt'><h1>%(title)s</h1><p>%(sub)s</p>
<div class='url'>%(url)s</div></div><div class='pic'><img src='%(img)s' alt=''></div></div></body></html>"""


CROP_JS = """(function(){var c=document.getElementById('c'),x=c.getContext('2d'),W=c.width,H=c.height,
d=x.getImageData(0,0,W,H).data,b=[d[0],d[1],d[2],d[3]],x0=W,y0=H,x1=0,y1=0;
for(var y=0;y<H;y+=2)for(var i=0;i<W;i+=2){var k=(y*W+i)*4;
if(Math.abs(d[k]-b[0])+Math.abs(d[k+1]-b[1])+Math.abs(d[k+2]-b[2])+Math.abs(d[k+3]-b[3])>40){if(i<x0)x0=i;if(i>x1)x1=i;if(y<y0)y0=y;if(y>y1)y1=y;}}
if(x1<=x0)return c.toDataURL('image/png');var m=Math.round(0.06*Math.max(x1-x0,y1-y0));
x0=Math.max(0,x0-m);y0=Math.max(0,y0-m);x1=Math.min(W,x1+m);y1=Math.min(H,y1+m);
var o=document.createElement('canvas');o.width=x1-x0;o.height=y1-y0;var ox=o.getContext('2d');
if(b[3]>0){ox.fillStyle='rgb('+b.slice(0,3).join(',')+')';ox.fillRect(0,0,o.width,o.height);}
ox.drawImage(c,x0,y0,o.width,o.height,0,0,o.width,o.height);return o.toDataURL('image/png');})()"""


def _shot(cdp, w: int, h: int) -> bytes:
    cdp.call("Emulation.setDeviceMetricsOverride", {"width": w, "height": h, "deviceScaleFactor": 1, "mobile": False})
    time.sleep(0.4)
    r = cdp.call("Page.captureScreenshot", {"format": "png", "clip": {"x": 0, "y": 0, "width": w, "height": h, "scale": 1}})
    return base64.b64decode(r["data"])


def _write_page(cdp, page: str) -> None:
    from check_site_nav import _eval
    _eval(cdp, "document.open();document.write(%s);document.close();0" % json.dumps(page))
    _eval(cdp, "document.fonts.ready.then(function(){return 1;})")
    time.sleep(0.8)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--site", default=os.path.join(ROOT, "site"))
    a = ap.parse_args(argv)
    from check_site_nav import _cdp_session, _eval, _wait_ready
    os.makedirs(ASSETS, exist_ok=True)
    with _cdp_session(a.site) as (cdp, base):
        if cdp is None:
            print(base, file=sys.stderr)
            return 1
        cdp.sock.settimeout(60)
        cdp.call("Emulation.setDeviceMetricsOverride", {"width": 1400, "height": 1000, "deviceScaleFactor": 2, "mobile": False})
        cdp.call("Page.navigate", {"url": f"{base}/hypercube/index.html?theme=dark"})
        _wait_ready(cdp, settle=0.5)
        time.sleep(2.5)   # the standard view, turned a little
        _eval(cdp, "playing = false; 0")
        time.sleep(0.3)
        img = _eval(cdp, CROP_JS)   # the figure cut to its drawing, with a margin
        if not img or not img.startswith("data:image/png"):
            print("site_icons: no canvas on the hypercube page", file=sys.stderr)
            return 1
        cdp.call("Page.navigate", {"url": f"{base}/index.html"})
        _wait_ready(cdp, settle=0.3)
        _write_page(cdp, CARD % {"w": OG_SIZE[0], "h": OG_SIZE[1], "title": html.escape(SITE_TITLE),
                                 "sub": html.escape(SITE_SUBTITLE), "url": html.escape(SITE_BASE_URL.split("//")[1]),
                                 "img": img})
        og = _shot(cdp, *OG_SIZE)
        from site_meta import favicon_svg
        square = favicon_svg(fixed_size=180, colour="#1b1f24", background="#fdfcfa")   # a touch icon is opaque
        _write_page(cdp, "<!DOCTYPE html><html><head><style>html,body{margin:0;width:180px;height:180px;overflow:hidden}"
                         "svg{display:block;width:180px;height:180px}</style></head><body>" + square + "</body></html>")
        icon = _shot(cdp, 180, 180)
    for name, data in (("og-image.png", og), ("apple-touch-icon.png", icon)):
        with open(os.path.join(ASSETS, name), "wb") as f:
            f.write(data)
        print(f"site_icons: wrote tools/site_assets/{name} ({len(data)} bytes)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
