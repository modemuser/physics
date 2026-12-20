#!/usr/bin/env python3
"""Visuals: one page, site/visuals/index.html (18 Dec).

18 Dec: "remove the iframe thingies and have one visuals page that is coherent, that shows you everything". The
page is built by visuals/modem/build.py: four layers (the machine, the modem, spacetime, the stages) on one clock and
one chosen particle, every number from the package. The scenes once shown in frames are gone from the site; what was
worth keeping is rebuilt as a panel of the page, and what was dropped, and why, is in visuals/DROPPED.md.
No redirects while we build (rule 11): no visuals address was ever published, so the old ones simply end.

    python tools/build_visuals.py [--site site]
"""
from __future__ import annotations

import argparse
import os
import shutil
import sys

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, "tools"))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))


def build(site_dir: str) -> str:
    from visuals.modem import build as page
    out = os.path.join(site_dir, "visuals")
    if os.path.isdir(out):   # a page rebuilt from nothing: no old scene, frame or library is left behind
        shutil.rmtree(out)
    os.makedirs(out)
    return page.build(site_dir)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--site", default=os.path.join(ROOT, "site"))
    a = ap.parse_args(argv)
    path = build(os.path.abspath(a.site))
    print(f"build_visuals: {os.path.relpath(path, ROOT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
