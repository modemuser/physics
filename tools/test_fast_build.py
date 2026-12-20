#!/usr/bin/env python3
"""The fast build of the site: the same pages as the full build, and fast (the owner, 16 Dec: "3.5 minutes is not fast
iterating ... maybe we can split it up into site and PDFs").

TARGETS (the timings on an idle machine, load average under 4; tools/build_site.sh --fast):
  - after one book section is edited, a --fast rebuild takes under 30 s of wall time;
  - a cold --fast build (no .cache/) takes under 90 s.
On a busy machine (load 4 or more) a timing is measured and printed, and not judged.

THE GUARD (test_fast_pages_are_the_full_pages): the fast build changes how the pages are made (side by side, each
generator skipped when nothing it reads has changed, each pandoc pass kept), never what they contain. The full build's
pages (BUILD_NO_TEX=1: no PDFs, no caches) are compared, file by file, with the pages of a --fast build from an empty
site/ on warm caches; both on the same commit, so the version stamps agree too. Ignored, each for its reason: the
seconds a page reports it took (feynman.html); site/progress.html, whose packed data scripts/one_map.py does not make byte for byte alike twice
(a gzip stream and the day; it is made the same way in both builds).

    python tools/test_fast_build.py                 the guard, then the two timings (about 5 minutes)
    python tools/test_fast_build.py guard|section|cold

The site/ folder is rebuilt by this tool; docs/MAP.md, docs/MAP-old.md, docs/SPINE-INDEX.md and docs/ESTABLISHED.md
(generated, not tracked; the build rewrites them) are put back as they were, and so is the touched section.
"""
from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SITE = os.path.join(ROOT, "site")
BUILD = os.path.join(ROOT, "tools", "build_site.sh")
SECTION_BUDGET = 30.0     # seconds: a --fast rebuild after one section is edited
COLD_BUDGET = 90.0        # seconds: a --fast build with no .cache/
IDLE_LOAD = 4.0           # a timing is judged only below this load average
TRACKED_OUTPUTS = ("docs/MAP.md", "docs/MAP-old.md", "docs/SPINE-INDEX.md", "docs/ESTABLISHED.md")
SECTION = os.path.join("paper", "book", "a-frame-the-holon", "eight-masses.tex")

_SECONDS = re.compile(rb"\(\d+(?:\.\d+)? s\)|in \d+(?:\.\d+)? s\b")
_SKIP = {"progress.html"}


def _python() -> str:
    venv = os.path.join(ROOT, ".venv", "bin", "python")
    return os.environ.get("PYTHON") or (venv if os.path.exists(venv) else sys.executable)


def _build(*args: str, **env: str) -> float:
    e = dict(os.environ, PYTHON=_python(), **env)
    t0 = time.monotonic()
    r = subprocess.run(["bash", BUILD, *args], cwd=ROOT, env=e, capture_output=True, text=True)
    secs = time.monotonic() - t0
    if r.returncode:
        raise AssertionError(f"build_site.sh {' '.join(args)} failed:\n{r.stdout[-3000:]}\n{r.stderr[-3000:]}")
    return secs


class _Kept:
    """The tracked files the build rewrites (and a touched section) are put back as they were."""

    def __init__(self, *rels: str):
        self.saved = {rel: open(os.path.join(ROOT, rel), "rb").read() for rel in rels if os.path.exists(os.path.join(ROOT, rel))}

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        for rel, data in self.saved.items():
            with open(os.path.join(ROOT, rel), "wb") as f:
                f.write(data)


def _load() -> float:
    return os.getloadavg()[0]


def _norm(rel: str, data: bytes) -> bytes:
    return _SECONDS.sub(b"(s)", data) if rel.endswith(".html") else data


def _snapshot(dst: str) -> None:
    shutil.copytree(SITE, dst, symlinks=True)


def compare(a: str, b: str) -> list[str]:
    """What differs between two built sites, after the normalisation above."""
    def files(top):
        out = set()
        for d, _, fs in os.walk(top):
            for f in fs:
                out.add(os.path.relpath(os.path.join(d, f), top))
        return out
    fa, fb = files(a), files(b)
    bad = [f"only in the fast build: {r}" for r in sorted(fa - fb)] + [f"only in the full build: {r}" for r in sorted(fb - fa)]
    for rel in sorted(fa & fb):
        if rel in _SKIP:
            continue
        x, y = open(os.path.join(a, rel), "rb").read(), open(os.path.join(b, rel), "rb").read()
        if x != y and _norm(rel, x) != _norm(rel, y):
            bad.append(f"differs: {rel}")
    return bad


def test_fast_pages_are_the_full_pages() -> None:
    with _Kept(*TRACKED_OUTPUTS), tempfile.TemporaryDirectory(prefix="fastbuild-") as tmp:
        _build("--fast")                                        # the caches warm
        _build("--skip-url-check", BUILD_NO_TEX="1", WEBBOOK_NO_CACHE="1", WEBBOOK_WORKERS="1")   # the full build
        _snapshot(os.path.join(tmp, "full"))
        shutil.rmtree(SITE)
        secs = _build("--fast")                                 # from an empty site/, on the warm caches
        _snapshot(os.path.join(tmp, "fast"))
        bad = compare(os.path.join(tmp, "fast"), os.path.join(tmp, "full"))
        n = sum(len(fs) for _, _, fs in os.walk(os.path.join(tmp, "full")))
        assert not bad, f"{len(bad)} of {n} files differ:\n  " + "\n  ".join(bad[:40])
        print(f"ok test_fast_pages_are_the_full_pages: {n} files alike (the fast build from an empty site/: {secs:.1f} s, load {_load():.1f})")


def _judge(name: str, secs: float, budget: float, load: float) -> None:
    if load >= IDLE_LOAD:
        print(f"skip {name}: {secs:.1f} s at load {load:.1f} (the target, under {budget:.0f} s, is judged below load {IDLE_LOAD:.0f})")
        return
    assert secs < budget, f"{name}: {secs:.1f} s at load {load:.1f}; the target is under {budget:.0f} s"
    print(f"ok {name}: {secs:.1f} s at load {load:.1f} (target under {budget:.0f} s)")


def bench_one_section_rebuild_is_under_30_s() -> None:
    """TARGET: one book section edited, a --fast rebuild in under 30 s on an idle machine."""
    with _Kept(*TRACKED_OUTPUTS, SECTION):
        _build("--fast")                                        # everything current first
        with open(os.path.join(ROOT, SECTION), "a", encoding="utf-8") as f:
            f.write("\n% a probe of tools/test_fast_build.py\n")
        load = _load()
        secs = _build("--fast")
    _judge("bench_one_section_rebuild_is_under_30_s", secs, SECTION_BUDGET, max(load, _load()))


def bench_cold_fast_build_is_under_90_s() -> None:
    """TARGET: a --fast build with no .cache/ in under 90 s on an idle machine."""
    with _Kept(*TRACKED_OUTPUTS):
        shutil.rmtree(os.path.join(ROOT, ".cache"), ignore_errors=True)
        load = _load()
        secs = _build("--fast")
    _judge("bench_cold_fast_build_is_under_90_s", secs, COLD_BUDGET, max(load, _load()))


CHECKS = {"guard": test_fast_pages_are_the_full_pages, "section": bench_one_section_rebuild_is_under_30_s,
          "cold": bench_cold_fast_build_is_under_90_s}

if __name__ == "__main__":
    names = sys.argv[1:] or list(CHECKS)
    for nm in names:
        CHECKS[nm]()
