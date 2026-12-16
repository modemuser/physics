"""Visuals: the slideshow of interactive pieces, back on the site (16 Dec).

The targets, each a test:
  * the page lists exactly the kept pieces: the modem first (the machine ticking, 16 Dec), then the rest in the
    book's order (the order of the sections they link to in paper/book.tex); the modem is a link, not a frame;
  * the holodeck is parked: the Tools bar is exactly Tables, Hypercube, Feynman diagrams, Visuals, and a built site
    holds no holodeck page;
  * no dropped piece appears (visuals/DROPPED.md names each with its reason);
  * every piece loads from the static site: no fetch, no request to a server, no external address, and every local
    script, style and frame it names is in the built site;
  * the tick's default speed is the old lowest setting (one tick a second) or slower, with the dial kept;
  * every count a piece shows equals today's package: the 240 roots, the eight rings of thirty, w^30 = 1, the day
    vector, the 23 rings of the tick, the nuclear chart's nuclides (physics.data.iaea), the elements' Z;
  * no retired word.

    python tools/test_visuals.py      (or pytest tools/test_visuals.py)
"""
from __future__ import annotations
from physics.modem import day_sums

import json
import pathlib
import re
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "src" / "python"))

import numpy as np  # noqa: E402

# The targets: what is kept (scene folder -> the book section it belongs to), what is dropped.
MODEM = ("modem", "the-hinge")              # first, and a link only: another car rebuilds it as visuals/modem.html
KEPT = {
    "tick": "frames-stack",                  # eight rings of thirty
    "space-time": "space-time",              # the cube, the storeys and the walks
    "stages": "other-link-sets",
    "sixteen": "one-generation",
    "nuclear-chart": "nucleus-in-units-of-e8",
    "elements": "nucleus-in-units-of-e8",
}
DROPPED = ("engine", "three-views", "nine-holons", "nesting", "places", "four-waves", "row-of-seven", "row7", "quantum-walk")
OLD_LOWEST_SPEED = 1                          # the old dial: min 1, default 4 ticks a second
RETIRED = re.compile(r"\bplates?\b|holon[ _-]?nets?|\bworld\b|\btower\b|\bspine\b|\bropes?\b|\bgates?\b|\bNOR\b"
                     r"|\bNAND\b|\btom\b|the-one|(?<!\.)\bfloors?\b|\bslabs?\b|\bwall\b|(?<![-#])\bhinge\b|\bmembrane\b"
                     r"|one cell a tick|one link a tick|old labels?", re.I)
TICK_AS_W = re.compile(r"W\u00b3\u2070|W\^30|W\u03b1")      # the tick is lowercase w
OLD_MAP_ID = re.compile(r"\b(?:BOD|WAL|QUA|BOT|STA|MAT|COS|EIN|PRJ)-\d+")

_SITE: pathlib.Path | None = None


def _site() -> pathlib.Path:
    global _SITE
    if _SITE is None:
        import build_visuals
        _SITE = pathlib.Path(tempfile.mkdtemp(prefix="visuals-site-"))
        build_visuals.build(str(_SITE))
    return _SITE


def _index() -> str:
    return (_site() / "visuals" / "index.html").read_text(encoding="utf-8")


def _book_order() -> list[str]:
    """The book's sections in the order paper/book.tex inputs them."""
    tex = (ROOT / "paper" / "book.tex").read_text(encoding="utf-8")
    return [m.group(1).split("/")[-1] for m in re.finditer(r"\\input\{book/([^}]+)\}", tex)]


def _shipped(f: pathlib.Path) -> str:
    """What a file of the built Visuals ships; for the index, its pieces only (the bars and footer are the site's)."""
    txt = f.read_text(encoding="utf-8")
    if f.name == "index.html" and f.parent.name == "visuals":
        txt = "\n".join(re.findall(r"<section class='piece'.*?</section>", txt, re.S))
    return txt


def _scene_data(key: str) -> dict:
    js = (_site() / "visuals" / key / "data.js").read_text(encoding="utf-8")
    return json.loads(js.split("=", 1)[1].strip().rstrip(";"))


def test_page_lists_the_kept_pieces_in_book_order() -> None:
    order = _book_order()
    for key, sec in KEPT.items():
        assert sec in order, f"{key}: book section {sec} is not in paper/book.tex"
    want = [MODEM[0]] + sorted(KEPT, key=lambda k: (order.index(KEPT[k]), list(KEPT).index(k)))
    got = re.findall(r"<section class='piece' id='([a-z0-9-]+)'", _index())
    assert got == want, f"pieces {got}, want {want}"
    modem = _index().split(f"id='{MODEM[0]}'", 1)[1].split("</section>", 1)[0]
    assert "<iframe" not in modem and re.search(r"href='(modem\.html|modem/scene\.html)'", modem), "the modem: a link"
    for key, sec in [MODEM, *KEPT.items()]:
        block = _index().split(f"id='{key}'", 1)[1].split("</section>", 1)[0]
        assert re.search(r"<h2[ >]", block), f"{key}: no heading"
        assert f"#{sec}'" in block, f"{key}: no link to its book section {sec}"


def test_no_dropped_piece_appears() -> None:
    comp = _site() / "visuals"
    for name in DROPPED:
        assert not (comp / name).exists(), f"dropped piece {name} is in the site"
        for f in comp.rglob("*.html"):
            assert f"{name}/scene.html" not in f.read_text(encoding="utf-8"), f"{f.name} links dropped {name}"
    st = (comp / "space-time" / "scene.html").read_text(encoding="utf-8")
    assert "row7" not in st.lower() and "row 7" not in st.lower(), "the row of seven is still in space-time"
    listed = (ROOT / "visuals" / "DROPPED.md").read_text(encoding="utf-8")
    for name in ("row of seven", "three views", "a root on its coil", "nesting", "places", "engine"):
        assert name in listed.lower(), f"DROPPED.md does not list {name}"


def test_every_piece_loads_from_the_static_site() -> None:
    comp = _site() / "visuals"
    bad: list[str] = []
    for f in sorted(comp.rglob("*")):
        if f.suffix not in (".html", ".js", ".css"):
            continue
        txt = _shipped(f)
        rel = f.relative_to(comp)
        for pat in (r"\bfetch\s*\(", r"XMLHttpRequest", r"WebSocket", r"EventSource", r"localhost", r"server\.py",
                    r"https?://"):
            if re.search(pat, txt):
                bad.append(f"{rel}: {pat}")
        for m in re.finditer(r"""(?:src|href)\s*=\s*["']([^"'#?]+)""", txt):
            u = m.group(1)
            if u.startswith(("data:", "javascript:", "mailto:")) or "${" in u or "+" in u:
                continue
            target = (f.parent / u).resolve()
            inside = comp.resolve() in target.parents
            if inside and not target.exists():
                bad.append(f"{rel}: missing {u}")
            if not inside and not re.fullmatch(r"(\.\./)+(claims/CRY-\d+\.html|book/[a-z0-9-]+\.html|index\.html|site\.css|[a-z-]+\.html"
                                               r"|holodeck/index\.html|hypercube/index\.html|sheets/index\.html)", u):
                bad.append(f"{rel}: leaves the visuals for {u}")
    assert not bad, "not static:\n" + "\n".join(bad[:30])


def test_the_tick_is_not_the_coxeter_element() -> None:
    """The drawing's eight rings of thirty are E8's Coxeter element's orbits; the tick w is another element of order
    thirty, with its own 23 rings (orbits(tick_matrix())). The visible text names the tick's 23 rings and never gives the tick
    eight rings."""
    from physics.machine import tick as T
    from physics.math.e8 import orbits
    from physics.modem import day_sums
    n = len(orbits(T.tick_matrix()))
    scene = (_site() / "visuals" / "tick" / "scene.html").read_text(encoding="utf-8")
    vis = re.sub(r"<script\b.*?</script>|<style\b.*?</style>", " ", scene, flags=re.S)
    vis = re.sub(r"<[^>]+>", ". ", vis)
    block = _index().split("id='tick'", 1)[1].split("</section>", 1)[0]
    block = re.sub(r"<[^>]+>", ". ", block)
    for where, txt in (("index", block), ("scene", vis)):
        assert re.search(rf"\b{n} rings\b", txt), f"{where}: the tick's {n} rings are not named"
        bad = re.findall(r"tick[^.;]*?\b(?:8|eight) rings", txt, re.I)
        assert not bad, f"{where}: the tick given eight rings: {bad}"
        assert "Coxeter" in txt, f"{where}: the drawing's eight rings are not said to be the Coxeter element's"


def test_the_tick_is_slow_by_default() -> None:
    s = (_site() / "visuals" / "tick" / "scene.html").read_text(encoding="utf-8")
    m = re.search(r'id="deck-speed"[^>]*min="(\d+)"[^>]*max="(\d+)"[^>]*value="(\d+)"', s)
    assert m, "the speed dial is gone"
    lo, hi, val = (int(x) for x in m.groups())
    assert lo <= OLD_LOWEST_SPEED < hi, f"dial {lo}..{hi}"
    assert val <= OLD_LOWEST_SPEED, f"default speed {val} > the old lowest {OLD_LOWEST_SPEED}"
    js = re.search(r"\bspeed:\s*(\d+(?:\.\d+)?)", s)
    assert js and float(js.group(1)) <= OLD_LOWEST_SPEED, "the script's starting speed is not the slow one"


def test_counts_equal_todays_package() -> None:
    from physics.math.e8 import ROOTS, orbits, word
    from physics.machine import tick as T
    from physics.math.counts import DAY
    from physics.data import iaea
    for key in ("tick", "sixteen"):
        d = _scene_data(key)
        assert d["day"] == DAY == T.tick_order() == 30, f"{key}: w^30 = 1"
        roots = {tuple(r["coords"]) for r in d["roots"]}
        assert len(d["roots"]) == len(ROOTS) == 240 and roots == {tuple(r) for r in ROOTS}, f"{key}: the 240 roots"
        W = T.tick_matrix()
        idx = {tuple(r["coords"]): r["i"] for r in d["roots"]}
        assert all(idx[tuple(int(x) for x in W @ np.array(r["coords"]))] == r["wperm"] for r in d["roots"]), key
        radii: dict[float, int] = {}
        for r in d["roots"]:
            x, y = (r["x"], r["y"]) if "x" in r else r["cox"][:2]
            k = round(float(np.hypot(x, y)), 4)
            radii[k] = radii.get(k, 0) + 1
        cox = orbits(word(range(1, 9)))      # E8's own Coxeter element: the eight rings of thirty in its plane
        assert sorted(radii.values()) == sorted(len(o) for o in cox) == [30] * 8, f"{key}: rings {radii}"
    t = _scene_data("tick")
    assert tuple(t["b"]) == day_sums.day_vector(), "the day vector"
    assert sorted(r["length"] for r in t["rings"]) == sorted(len(r) for r in orbits(T.tick_matrix())), "the tick's 23 rings"
    n = _scene_data("nuclear-chart")
    chart = set(zip(n["cols"]["z"], n["cols"]["n"]))
    assert n["meta"]["count"] == len(chart) == len(iaea.ground_states()), "the nuclear chart's nuclides"
    assert chart == set(iaea.ground_states()), "the nuclear chart's (Z, N) are IAEA's ground states"
    e = _scene_data("elements")
    assert len(e["names"]) == len(e["sym"]) == 118
    assert all(iaea.element_z(s) == int(z) for z, s in e["sym"].items()), "the elements' Z"


def test_the_site_guards_pass_and_claim_links_resolve() -> None:
    """Every built page passes check_forbidden's site list and test_layout_names' retired words, names no old-map
    id, and every claims/ link is a record with a claim page."""
    import check_forbidden as CF
    sys.path.insert(0, str(ROOT / "src" / "python" / "physics" / "tests"))
    import test_layout_names as TL
    ids = set()
    for f in (ROOT / "registry" / "results").glob("*.jsonl"):
        ids |= set(re.findall(r'"id":\s*"([A-Z]+-\d+)"', f.read_text(encoding="utf-8")))
    built_claims = ROOT / "site" / "claims"
    bad: list[str] = []
    for f in sorted((_site() / "visuals").rglob("*")):
        if f.suffix not in (".html", ".js"):
            continue
        raw = _shipped(f)
        rel = f.relative_to(_site()).as_posix()
        for rx in (CF.SITE_FORB_CI_RE, CF.SITE_FORB_CS_RE, CF.SITE_ROPE_RE, CF.FORB_CI_RE, CF.FORB_CS_RE):
            bad += [f"{rel}: {m.group(0)!r}" for m in rx.finditer(raw)]
        if f.suffix == ".html":
            bad += [f"{rel}: {m.group(0)!r}" for m in CF.SITE_PUBLIC_STATE_RE.finditer(CF._site_visible_text(rel, raw))]
        for m in TL._RETIRED.finditer(raw):
            if not TL._KEPT.search(raw[max(0, m.start() - 12):m.end() + 12]):
                bad.append(f"{rel}: retired {m.group(0)!r}")
        bad += [f"{rel}: old-map id {m.group(0)}" for m in OLD_MAP_ID.finditer(raw)]
        for cid in re.findall(r"claims/([A-Z]+-\d+)\.html", raw):
            if cid not in ids or (built_claims.is_dir() and not (built_claims / f"{cid}.html").is_file()):
                bad.append(f"{rel}: claim link {cid} does not resolve")
    assert not bad, f"{len(bad)} hits:\n" + "\n".join(bad[:30])


def test_the_holodeck_is_parked() -> None:
    from site_common import SITE_SECTIONS
    tools = next(s for s in SITE_SECTIONS if s[0] == "tools")
    assert [lab for _k, lab, _a in tools[3]] == ["Tables", "Hypercube", "Feynman diagrams", "Visuals"], tools[3]
    assert not tools[2].startswith("holodeck/"), "the Tools bar opens the holodeck"
    nav = (ROOT / "docs" / "SITE-NAV.md").read_text(encoding="utf-8")
    assert "`Tables · Hypercube · Feynman diagrams · Visuals`" in nav, "docs/SITE-NAV.md"
    sh = (ROOT / "tools" / "build_site.sh").read_text(encoding="utf-8")
    assert "holodeck/build.py" not in sh, "build_site.sh still builds the holodeck"
    built = ROOT / "site"
    if built.is_dir():
        pages = [p.relative_to(built).as_posix() for p in built.rglob("*.html")]
        assert not [p for p in pages if p.startswith("holodeck/")], "site/ holds holodeck pages"
        for p in built.rglob("*.html"):
            assert not re.search(r"""(?:href|src)\s*=\s*["'][^"']*holodeck/""", p.read_text(encoding="utf-8", errors="replace")), \
                f"{p.name} links the holodeck"


def test_no_retired_word() -> None:
    hits: list[str] = []
    files = list((_site() / "visuals").rglob("*")) + list((ROOT / "visuals").rglob("*"))
    for f in files:
        if f.suffix not in (".html", ".js", ".css", ".md", ".py") or f.name in ("DROPPED.md", "NOTES.md"):
            continue
        for i, line in enumerate(_shipped(f).splitlines(), 1):
            for m in [*RETIRED.finditer(line), *TICK_AS_W.finditer(line), *OLD_MAP_ID.finditer(line)]:
                hits.append(f"{f.name}:{i}: {line[max(0, m.start() - 30):m.end() + 30].strip()}")
    assert not hits, f"retired words ({len(hits)}):\n" + "\n".join(hits[:30])


if __name__ == "__main__":
    fails = 0
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            try:
                fn()
                print(f"PASS {name}")
            except Exception as exc:  # noqa: BLE001
                fails += 1
                print(f"FAIL {name}: {str(exc)[:600]}")
    sys.exit(1 if fails else 0)
