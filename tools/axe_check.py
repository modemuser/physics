#!/usr/bin/env python3
"""Run axe-core on a sample of the built site in headless Chrome and list its violations by impact.

    python tools/axe_check.py [--site site] [--json out.json] [page ...]

The sample (AXE_SAMPLE) is the home page, Read, Method, the article, the hypercube, Visuals, one claim page and one
sheet. axe-core is not vendored: its axe.min.js is looked for at $AXE_JS, then in a node_modules/axe-core/ already on
this machine (AXE_SEARCH). Without it the check says so and runs nothing (exit 3); tools/test_site_meta.py then
reports the axe target as not checked rather than passed.

The target (tools/test_site_meta.py): no serious or critical violation on any page of the sample.
"""
from __future__ import annotations

import argparse
import glob
import json
import os
import sys
import time

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

AXE_SAMPLE = (
    "index.html",
    "note.html",
    "method.html",
    "article.html",
    "hypercube/index.html",
    "visuals/index.html",
    "claims/CRY-2094.html",
    "tables/cheatsheet.html",
)
AXE_SEARCH = (
    os.path.join(ROOT, "node_modules", "axe-core", "axe.min.js"),
    os.path.join(os.path.dirname(ROOT), "*", "node_modules", "axe-core", "axe.min.js"),        # beside the checkout
    os.path.join(os.path.dirname(ROOT), "*", "*", "node_modules", "axe-core", "axe.min.js"),
    "/usr/local/lib/node_modules/axe-core/axe.min.js",
    "/opt/homebrew/lib/node_modules/axe-core/axe.min.js",
)
SEVERE = ("serious", "critical")


def find_axe() -> str | None:
    env = os.environ.get("AXE_JS")
    if env and os.path.isfile(env):
        return env
    for pat in AXE_SEARCH:
        hits = sorted(glob.glob(pat))
        if hits:
            return hits[0]
    return None


def run_axe(site_dir: str, pages: list[str], axe_js: str, reduced_motion: bool = False) -> dict[str, list[dict]]:
    """{page: [violation {id, impact, help, nodes, targets}]} for each page of the sample."""
    from check_site_nav import _cdp_session, _eval, _wait_ready

    src = open(axe_js, encoding="utf-8").read()
    out: dict[str, list[dict]] = {}
    with _cdp_session(site_dir) as (cdp, base):
        if cdp is None:
            raise RuntimeError(base)
        cdp.sock.settimeout(180)   # axe on a long page takes a while
        cdp.call("Emulation.setDeviceMetricsOverride", {"width": 1280, "height": 900, "deviceScaleFactor": 1, "mobile": False})
        if reduced_motion:
            cdp.call("Emulation.setEmulatedMedia", {"features": [{"name": "prefers-reduced-motion", "value": "reduce"}]})
        for page in pages:
            t0 = time.time()
            cdp.call("Page.navigate", {"url": f"{base}/{page}"})
            time.sleep(0.3)
            _wait_ready(cdp, settle=0.4)
            _eval(cdp, src + ";0")
            res = cdp.call("Runtime.evaluate", {
                "expression": (
                    "axe.run(document, {resultTypes: ['violations']}).then(function (r) { return r.violations.map("
                    "function (v) { return {id: v.id, impact: v.impact, help: v.help, nodes: v.nodes.length, "
                    "targets: v.nodes.slice(0, 4).map(function (n) { return n.target.join(' '); })}; }); })"
                ),
                "awaitPromise": True, "returnByValue": True,
            })
            out[page] = res.get("result", {}).get("value") or []
            print(f"  axe {page}: {time.time() - t0:.1f} s", file=sys.stderr, flush=True)
    return out


def severe(results: dict[str, list[dict]]) -> list[str]:
    return [f"{p}: {v['impact']} {v['id']} ({v['nodes']} nodes: {', '.join(v['targets'])})"
            for p, vs in results.items() for v in vs if v.get("impact") in SEVERE]


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--site", default=os.path.join(ROOT, "site"))
    ap.add_argument("--json", default="")
    ap.add_argument("pages", nargs="*")
    a = ap.parse_args(argv)
    axe_js = find_axe()
    if not axe_js:
        print("axe_check: axe-core not found (set AXE_JS to an axe.min.js); nothing checked")
        return 3
    pages = a.pages or [p for p in AXE_SAMPLE if os.path.isfile(os.path.join(a.site, p))]
    results = run_axe(a.site, pages, axe_js)
    if a.json:
        with open(a.json, "w", encoding="utf-8") as f:
            json.dump(results, f, indent=1)
    for p, vs in results.items():
        counts = {}
        for v in vs:
            counts[v["impact"]] = counts.get(v["impact"], 0) + 1
        print(f"{p}: " + (", ".join(f"{k} {n}" for k, n in sorted(counts.items())) or "no violations"))
        for v in vs:
            print(f"   {v['impact']:9s} {v['id']:28s} {v['nodes']:4d}  {v['help']}")
    bad = severe(results)
    print(f"axe_check: {len(bad)} serious or critical across {len(results)} pages")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
