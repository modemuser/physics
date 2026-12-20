#!/usr/bin/env python3
"""Tests for shared collapsible numbered sections across the site (Item 4).

Checks:
  1. Shared CSS in site_common.SITE_CSS / site/site.css defines .sec-controls, .sec-toggle,
     .sec-chev, .sec-body, and @media print keeps every section open and hides controls.
  2. One shared JS implementation in tools/site_common.py (embedded on every page via
     theme_toggle_script()), never duplicated per page or generator.
  3. Sample pages with numbered sections (front page, papers, method, status pages) carry
     numbered headings (<span class="num">) and leave all sections unhidden without JS.
  4. Optional --browser check via Chrome CDP verifies live DOM toggles, Collapse all / Expand all,
     localStorage persistence across reload, and automatic opening for #anchors.
"""
from __future__ import annotations

import argparse
import glob
import os
import re
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from site_common import SITE_CSS  # noqa: E402

SAMPLE_PAGES: tuple[str, ...] = (
    "index.html",
    "note.html",
    "letter.html",
    "article.html",
    "book.html",
    "questions.html",
    "answers.html",
    "method.html",
    "status/index.html",
    "status/iaea.html",
    "status/nist.html",
    "status/pdg.html",
    "status/codata.html",
    "status/planck.html",
)


def test_shared_css_and_print_rules(site_dir: str) -> None:
    css_path = os.path.join(site_dir, "site.css")
    assert os.path.isfile(css_path), f"missing {css_path}"
    site_css = open(css_path, encoding="utf-8").read()
    assert site_css == SITE_CSS, "site/site.css out of sync with site_common.SITE_CSS"
    for tok in (".sec-controls", ".sec-ctl", "button.sec-toggle", ".sec-chev", ".sec-body[hidden]", ".sec-body-inline[hidden]"):
        assert tok in site_css, f"site.css missing {tok}"
    m_print = re.findall(r"@media print\s*\{(.*?)\n\}", site_css, re.S)
    print_css = "\n".join(m_print)
    assert ".sec-body[hidden]" in print_css and "display: block !important" in print_css, "print CSS must reveal collapsed .sec-body"
    assert ".sec-body-inline[hidden]" in print_css and "display: inline !important" in print_css, "print CSS must reveal collapsed .sec-body-inline"
    assert ".sec-controls" in print_css and "display: none !important" in print_css, "print CSS must hide .sec-controls"


def test_shared_script_and_sample_pages(site_dir: str) -> None:
    import site_common as sc

    assert hasattr(sc, "section_collapse_script"), "site_common missing section_collapse_script()"
    js = sc.section_collapse_script()
    for tok in ("sec-controls", "sec-toggle", "sec-label", "aria-expanded", "aria-controls", "localStorage", "hashchange", "Collapse all", "Expand all"):
        assert tok in js, f"section_collapse_script missing {tok}"
    assert js.index("btn.appendChild(lbl)") < js.index("btn.appendChild(chev)"), (
        "toggle chevron must be appended after section label/number, never before"
    )
    assert js in sc.theme_toggle_script(), "theme_toggle_script must include section_collapse_script"

    # Single implementation: other tools/scripts must not duplicate sec-controls / sec-toggle markup
    for folder in ("tools", "scripts"):
        for fp in glob.glob(os.path.join(ROOT, folder, "*.py")):
            base = os.path.basename(fp)
            if base in ("site_common.py", "test_collapse.py", "site_shots.py"):
                continue
            src = open(fp, encoding="utf-8").read()
            assert "sec-controls" not in src and "sec-toggle" not in src, f"duplicate collapse implementation in {fp}"

    for rel in SAMPLE_PAGES:
        fp = os.path.join(site_dir, rel)
        assert os.path.isfile(fp), f"missing {fp}"
        txt = open(fp, encoding="utf-8").read()
        assert "sec-controls" in txt and "aria-expanded" in txt, f"{rel} missing shared collapse script"
        assert re.search(r"<span class=['\"]num['\"]>", txt), f"{rel} has no <span class='num'> numbered headings"
        assert 'class="sec-body" hidden' not in txt and "class='sec-body' hidden" not in txt, f"{rel} statically hides sections without JS"


def test_browser_collapse(site_dir: str) -> None:
    import json
    import site_shots as ss
    import tempfile
    import time
    import urllib.request

    server, port = ss._start_server(site_dir)
    with tempfile.TemporaryDirectory() as profile_dir:
        proc, dbg_port = ss._start_chrome(ss.CHROME_BIN, profile_dir)
        cdp: ss._CDPClient | None = None
        try:
            targets = json.loads(urllib.request.urlopen(f"http://127.0.0.1:{dbg_port}/json/list", timeout=10).read())
            page_tgt = next((t for t in targets if t.get("type") == "page" and "webSocketDebuggerUrl" in t), None)
            if page_tgt is None:
                page_tgt = json.loads(urllib.request.urlopen(f"http://127.0.0.1:{dbg_port}/json/new?about:blank", timeout=10).read())
            cdp = ss._CDPClient(page_tgt["webSocketDebuggerUrl"])
            cdp.call("Page.enable")
            cdp.call("Runtime.enable")
            cdp.call("Emulation.setDeviceMetricsOverride", ss.build_device_metrics(1280, 900))

            def eval_js(expr: str):
                res = cdp.call("Runtime.evaluate", {"expression": expr, "returnByValue": True})
                if "exceptionDetails" in res:
                    raise RuntimeError(f"JS error: {res['exceptionDetails']}")
                return res.get("result", {}).get("value")

            def open_url(path: str) -> None:
                url = f"http://127.0.0.1:{port}/{path}"
                cdp.call("Page.navigate", {"url": url})
                deadline = time.time() + 15.0
                while time.time() < deadline:
                    state = eval_js("document.readyState")
                    if state == "complete":
                        break
                    time.sleep(0.05)
                time.sleep(0.15)

            for rel in ("letter.html", "book.html", "note.html", "index.html", "status/pdg.html"):
                open_url(rel)
                info = eval_js("""
                (function () {
                  var btns = Array.prototype.slice.call(document.querySelectorAll('button.sec-toggle'));
                  var ctl = document.querySelector('.sec-controls');
                  var allExpanded = btns.every(function (b) { return b.getAttribute('aria-expanded') === 'true'; });
                  var orderOk = btns.every(function (b) {
                    var num = b.querySelector('.num');
                    var chev = b.querySelector('.sec-chev');
                    if (!num || !chev) return false;
                    if (!(num.compareDocumentPosition(chev) & Node.DOCUMENT_POSITION_FOLLOWING)) return false;
                    var nr = num.getBoundingClientRect(), cr = chev.getBoundingClientRect(), br = b.getBoundingClientRect();
                    if (cr.left < nr.right - 1) return false;
                    if (!b.classList.contains('sec-toggle-runin') && Math.abs(br.right - cr.right) > 4) return false;
                    return true;
                  });
                  return { count: btns.length, hasCtl: !!ctl, allExpanded: allExpanded, orderOk: orderOk };
                })()
                """)
                assert info and info["hasCtl"], (rel, info)
                assert info["count"] >= 3, (rel, info)
                assert info["allExpanded"] is True, (rel, info)
                assert info["orderOk"] is True, f"{rel}: toggle precedes section number or is not on the right edge: {info}"

                # Collapse all -> persisted in localStorage -> reload stays collapsed
                after_col = eval_js("""
                (function () {
                  document.querySelector('[data-sec-action="collapse"]').click();
                  var btns = Array.prototype.slice.call(document.querySelectorAll('button.sec-toggle'));
                  var allClosed = btns.every(function (b) { return b.getAttribute('aria-expanded') === 'false'; });
                  var bodiesHidden = Array.prototype.slice.call(document.querySelectorAll('.sec-body, .sec-body-inline'))
                    .every(function (el) { return el.hidden === true; });
                  return { allClosed: allClosed, bodiesHidden: bodiesHidden };
                })()
                """)
                assert after_col["allClosed"] and after_col["bodiesHidden"], (rel, after_col)

                open_url(rel)
                after_reload = eval_js("""
                (function () {
                  var btns = Array.prototype.slice.call(document.querySelectorAll('button.sec-toggle'));
                  return btns.every(function (b) { return b.getAttribute('aria-expanded') === 'false'; });
                })()
                """)
                assert after_reload is True, f"{rel}: localStorage did not persist collapsed state on reload"

                # Toggle first section individually
                toggled = eval_js("""
                (function () {
                  var b = document.querySelector('button.sec-toggle');
                  b.click();
                  return b.getAttribute('aria-expanded');
                })()
                """)
                assert toggled == "true", (rel, toggled)

                # Expand all back for clean state
                eval_js("document.querySelector('[data-sec-action=\"expand\"]').click();")

            # Test anchor opens enclosing collapsed sections
            for rel, target_id in (
                ("letter.html", "the-phase-and-the-lepton-ratios."),
                ("book.html", "bell"),
                ("status/pdg.html", "pdg-koide_Q"),
            ):
                open_url(rel)
                eval_js("document.querySelector('[data-sec-action=\"collapse\"]').click();")
                open_url(f"{rel}#{target_id}")
                opened = eval_js(f"""
                (function () {{
                  var el = document.getElementById({target_id!r});
                  if (!el) return {{ found: false }};
                  var cur = el;
                  var allVisible = true;
                  while (cur && cur !== document.body) {{
                    if (cur.hidden) allVisible = false;
                    cur = cur.parentElement;
                  }}
                  var h = el.closest('h2, h3, h4, .runin') || el;
                  var btn = h.querySelector ? h.querySelector('button.sec-toggle') : null;
                  return {{
                    found: true,
                    allVisible: allVisible,
                    btnExpanded: btn ? btn.getAttribute('aria-expanded') : null
                  }};
                }})()
                """)
                assert opened["found"] and opened["allVisible"], (rel, target_id, opened)
                if opened["btnExpanded"] is not None:
                    assert opened["btnExpanded"] == "true", (rel, target_id, opened)
                # Reset localStorage
                eval_js("document.querySelector('[data-sec-action=\"expand\"]').click();")
            print("PASS test_browser_collapse (live Chrome CDP)")
        finally:
            if cdp is not None:
                cdp.close()
            proc.terminate()
            try:
                proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                proc.kill()
            server.shutdown()
            server.server_close()


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--site", default=os.path.join(ROOT, "site"))
    ap.add_argument("--browser", action="store_true", help="Run live Chrome CDP DOM checks")
    a = ap.parse_args(argv)
    site_dir = os.path.abspath(a.site)
    test_shared_css_and_print_rules(site_dir)
    test_shared_script_and_sample_pages(site_dir)
    if a.browser:
        test_browser_collapse(site_dir)
    print("test_collapse: all collapse checks passed (GREEN).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
