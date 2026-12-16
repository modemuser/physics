"""Run 2759: replace the retired words (plate, holon net, world) by today's words, in code and text.

Code (.py, .json, .toml under src/python, tools, scripts): Plate -> Raster (the screen's raster, modem.screen.raster),
HolonNet -> Holons, holon net -> screen, World -> Chronons (machine.chronon), world -> chronons; on the observer's
side (observer/, the sheets) a 'world' is the measured universe: WorldRow -> MeasuredRow, world -> measured.
Text (.tex, .md): plate -> screen, holon net -> screen, world -> universe; identifiers (with '_') as in code.
Kept, humanity's words: template, plateau, world line, world average, world-volume, the world as a whole (the
cosmology chapter's title and its URL).
"""
import re, sys, pathlib, subprocess

ROOT = pathlib.Path(sys.argv[1])
KEEP = re.compile(r"templat\w*|plateau\w*|platelet\w*|world[ -]?lines?|world[ -]averages?|world[ -]volumes?|"
                  r"the[ -]world[ -]as[ -]a[ -]whole|World[ -]as[ -]a[ -]Whole", re.I)


def case(word: str, like: str) -> str:
    if like.isupper() and len(like) > 1:
        return word.upper()
    if like[:1].isupper():
        return word[:1].upper() + word[1:]
    return word


def ident(tok: str, observer: bool) -> str:
    specials = {"WorldRow": "MeasuredRow", "world_table": "measured_table", "_world_chronons": "_all_chronons",
                "BothWaysPlate": "BothWaysRaster", "HolonNet": "Holons", "holonnet": "holons", "world_aG": "measured_aG",
                "ratio_world": "ratio_measured", "h_world": "h_measured"}
    if tok in specials:
        return specials[tok]
    tok = re.sub(r"holon_?nets?", lambda m: case("holons", m.group()), tok, flags=re.I)
    tok = re.sub(r"plates", lambda m: case("rasters", m.group()), tok, flags=re.I)
    tok = re.sub(r"plate", lambda m: case("raster", m.group()), tok, flags=re.I)
    tok = re.sub(r"worlds", lambda m: case("measured" if observer else "chronons", m.group()), tok, flags=re.I)
    tok = re.sub(r"world", lambda m: case("measured" if observer else "chronons", m.group()), tok, flags=re.I)
    return tok


def prose(s: str, code: bool, observer: bool) -> str:
    s = re.sub(r"\bholon[ -]nets?('s)?", lambda m: case("screen", m.group()) + (m.group(1) or ""), s, flags=re.I)
    if code:
        s = re.sub(r"\bplates\b", lambda m: case("rasters", m.group()), s, flags=re.I)
        s = re.sub(r"\bplate\b", lambda m: case("raster", m.group()), s, flags=re.I)
        w = "universe" if observer else "chronons"
        s = re.sub(r"\bthe World\b", "the Chronons", s)
        s = re.sub(r"\bWorld\b", lambda m: "Chronons", s) if not observer else re.sub(r"\bWorld\b", "Universe", s)
        s = re.sub(r"\bworlds\b", lambda m: case("universes" if observer else "chronons", m.group()), s, flags=re.I)
        s = re.sub(r"\bworld\b", lambda m: case(w, m.group()), s, flags=re.I)
    else:
        s = re.sub(r"\bplates\b", lambda m: case("screens", m.group()), s, flags=re.I)
        s = re.sub(r"\bplate\b", lambda m: case("screen", m.group()), s, flags=re.I)
        s = re.sub(r"\bworlds\b", lambda m: case("universes", m.group()), s, flags=re.I)
        s = re.sub(r"\bworld\b", lambda m: case("universe", m.group()), s, flags=re.I)
    return s


TOK = re.compile(r"[A-Za-z0-9_]*(?:plate|holon_?net|world)[A-Za-z0-9_]*", re.I)


def rewrite(text: str, code: bool, observer: bool) -> str:
    kept: list[str] = []
    def hold(m):
        kept.append(m.group()); return f"\x00{len(kept) - 1}\x00"
    t = KEEP.sub(hold, text)
    # identifiers: a token with '_' or with a capital inside, or any token in code that is not a plain word
    def tok(m):
        x = m.group()
        plain = re.fullmatch(r"(?i)plates?|worlds?|holonnet", x)
        if "_" in x or not plain or (code and x in ("Plate", "World", "HolonNet")):
            return ident(x, observer)
        return x
    t = TOK.sub(tok, t)
    t = prose(t, code, observer)
    return re.sub(r"\x00(\d+)\x00", lambda m: kept[int(m.group(1))], t)


files = subprocess.run(["git", "ls-files", "src/python", "tools", "scripts", "paper", "HOW-IT-WAS-MADE.md",
                        "docs/SITE-NAV.md", "procedure"], cwd=ROOT, capture_output=True, text=True).stdout.split()
n = 0
for f in files:
    p = ROOT / f
    if p.suffix not in (".py", ".json", ".toml", ".tex", ".md", ".sh", ".txt", ".html", ".js") or not p.exists():
        continue
    if f.startswith("paper/") and p.suffix != ".tex":
        continue
    if p.name in ("test_layout_names.py", "test_dictionary.py", "test_universe.py"):
        continue
    s = p.read_text(encoding="utf-8")
    code = p.suffix not in (".tex", ".md")
    observer = ("/observer/sheets/" in f or "/observer/nuclei/" in f or f.endswith("tools/build_sheets.py")
                or f.endswith("test_cosmos.py"))
    t = rewrite(s, code, observer)
    if t != s:
        p.write_text(t, encoding="utf-8"); n += 1
print(n, "files rewritten")
