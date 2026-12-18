#!/usr/bin/env python3
"""The generators of the site side by side, for tools/build_site.sh --fast (the fast loop for clicking through).

The generators write different folders of site/ (checked when this was written, 16 Dec: webbook the papers and
site/book/, claim_pages site/claims/, build_sheets site/tables/, build_status site/status/, the Feynman page
site/feynman.html, the dependence page site/dependence.html, the ledger page site/ledger.html, hypercube site/hypercube/). One thing is shared: the pages that link into
the book read site/book/anchors.json, which the book writes; they wait for it (tools/book_pages.py, BOOK_ANCHORS_READY),
so they can start at once and do their own work while the book is made.

Every generator except the web papers (which keep their own pandoc passes, .cache/webbook/) and the claim pages (which
read every record and write a page only where it changed) runs through tools/site_memo.py: not run at all when nothing
it reads has changed. SITE_JOBS (default 4) generators run at a time; the papers' own processes are WEBBOOK_WORKERS.

After the lanes, tools/build_site.sh lays tools/site_meta.py over every page (fast and full builds alike: the
description, preview card, canonical address, icons, skip link; robots.txt, sitemap.xml, feed.xml, 404.html). The
claim pages take it already in their lane (tools/claim_pages.py calls site_meta.decorate), so the last step rewrites
only the pages that changed.

    python tools/build_fast.py          (from tools/build_site.sh --fast; the site's root is site/)
"""
from __future__ import annotations

import concurrent.futures
import os
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PY = sys.executable


def lanes() -> list[tuple[str, list[list[str]]]]:
    memo = lambda name, *cmd: [PY, "tools/site_memo.py", name, *cmd]
    webbook = [[PY, "tools/test_webbook_ids.py", "--ids"], [PY, "scripts/webbook.py"], [PY, "tools/test_webbook_ids.py", "--aliases"]]
    out = [("webbook", webbook)]   # first: the others may wait for its anchors
    # the holodeck is parked (16 Dec): not built
    out += [
        ("build_status", [memo("build_status", "tools/build_status.py")]),
        ("claim_pages", [[PY, "tools/claim_pages.py"]]),
        ("build_sheets", [memo("build_sheets", "tools/build_sheets.py", "--no-tex")]),
        ("feynman", [memo("feynman", "tools/build_feynman_page.py")]),
        ("dependence", [memo("dependence", "tools/build_dependence_page.py")]),
        ("ledger", [memo("ledger", "tools/build_ledger_page.py")]),
        ("hypercube", [memo("hypercube", "tools/hypercube.py", "--site", "site")]),
    ]
    return out


def main() -> int:
    jobs = max(1, int(os.environ.get("SITE_JOBS", "4") or 4))
    flag_dir = tempfile.mkdtemp(prefix="site-anchors-")
    flag = os.path.join(flag_dir, "ready")
    env = dict(os.environ, BOOK_ANCHORS_READY=flag)
    env.setdefault("WEBBOOK_WORKERS", str(jobs))
    logs = tempfile.mkdtemp(prefix="site-lanes-")
    t0 = time.monotonic()

    def run(lane):
        name, cmds = lane
        start = time.monotonic()
        log = os.path.join(logs, name + ".log")
        code = 0
        try:
            with open(log, "w") as f:
                for cmd in cmds:
                    code = subprocess.run(cmd, cwd=ROOT, env=env, stdout=f, stderr=subprocess.STDOUT).returncode
                    if code:
                        break
        finally:
            if name == "webbook":
                open(flag, "w").close()   # done or failed: nobody waits for the book any longer
        return name, code, time.monotonic() - start, log

    failed = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        for name, code, secs, log in ex.map(run, lanes()):
            text = open(log).read().rstrip()
            last = text.splitlines()[-1] if text else ""
            print(f"  {name:13s} {secs:6.1f} s  {'FAILED' if code else ''}{last[:110]}", flush=True)
            if code:
                failed.append((name, text))
    for name, text in failed:
        print(f"== {name} failed:\n{text}", file=sys.stderr)
    print(f"  the generators: {time.monotonic() - t0:.1f} s ({jobs} at a time)")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
