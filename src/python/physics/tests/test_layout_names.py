"""One object, one name, one place (Tom, 16 Dec: "E8 is just a bunch of algebra, so it should be in math. Maybe we need a
thin wrapper around it in the machine ... doesn't the screen maybe belong in the machine as well? We have many names
now. Screen, it's made from a holon net. I don't know, what is a good name?").

The layout these targets state (the coordinator's call, from the structure):
  math/e8      the algebra and its lattice: no tick, no time.
  machine      what ticks, three things only: the tick (one turn of the nine reflections), the chronon (a root and its
               thirty bits), the holon (one E8 under the tick: a thin wrapper of math.e8 that adds the step and nothing
               else).
  modem        the screen: the holons as the projection shows them, E8's lattice cut and projected onto the tick's
               five-fold plane, in depths (the Penrose layers). One name, "the screen" (a holographic screen in the
               standard sense); "holon net" and "plate" are retired everywhere: module names are the text's words and
               the text uses the module names, and no retired name is kept, not as an alias, not in the dictionary
               (Tom, 16 Dec: "module names have to reflect the text and vice versa ... not carry old baggage with us.
               The old baggage is just how we got here"). The screen is the modem's because a projection makes it: one
               holon's lattice is its own dual (det Cartan = 1), so the many holons on the screen are the one holon's
               points seen through the projection, not a second object in the machine.
Applied by the four-way move (run 2751's table, sims/run2751).
"""
from __future__ import annotations

import importlib
import pathlib
import re

from physics.tests.targets import expected_failure, run_module

PKG = pathlib.Path(__file__).resolve().parents[1]


def _modules(folder: str) -> set[str]:
    d = PKG / folder
    return {p.stem for p in d.glob("*.py") if p.stem != "__init__"} | {p.name for p in d.iterdir() if p.is_dir() and (p / "__init__.py").exists()}


@expected_failure("the machine holds more than the tick, the chronon and the holon until the four-way move (run 2751)")
def test_the_machine_is_three_things() -> None:
    assert _modules("machine") == {"tick", "chronon", "holon"}


@expected_failure("no machine.holon yet: E8 is used straight from physics.math.e8")
def test_the_holon_is_a_thin_wrapper_of_the_algebra() -> None:
    """machine.holon imports only math.e8 and machine.tick, and adds the step: holon.step(state) is the tick on E8's
    240 roots, and stepping DAY times gives the state back."""
    holon = importlib.import_module("physics.machine.holon")
    src = pathlib.Path(holon.__file__).read_text(encoding="utf-8")
    imports = {l.split()[1] for l in src.splitlines() if l.startswith(("import ", "from ")) and "physics" in l}
    assert imports <= {"physics.math.e8", "physics.machine.tick", "physics.math", "physics.machine"}
    s0 = holon.start()
    s = s0
    for _ in range(holon.DAY):
        s = holon.step(s)
    assert s == s0


def test_one_name_for_the_screen() -> None:
    """No module named holons, holon_net, plate or meeting_plate anywhere in the package; the screen lives in
    modem/screen/."""
    names = {p.stem for p in PKG.rglob("*.py") if "tests" not in p.parts}
    assert not names & {"holons", "holon_net", "plate", "meeting_plate", "holon_meetings", "world", "world_meetings"}
    assert (PKG / "modem" / "screen" / "__init__.py").exists()


# Retired (Tom, 16 Dec): "plate" and "holon net" (the modem's screen), "world" (the machine's chronons). Humanity's
# names that contain the letters stay: a world line, a world average (the PDG's), a world-volume; "template" and the
# like are other words.
_RETIRED = re.compile(r"\bplates?\b|\bholon[ _-]?nets?\b|holonnet|plate|world", re.I)
_KEPT = re.compile(r"world[ -]?lines?|world[ -]averages?|world[ -]volumes?|template|platelets?|plateaus?|plateaux", re.I)


def _retired_hits(text: str) -> int:
    return len(_RETIRED.findall(_KEPT.sub("", text)))


def _scanned() -> list[pathlib.Path]:
    root = PKG.parents[2]
    files = [p for p in PKG.rglob("*") if p.is_file() and p.suffix in (".py", ".json", ".md", ".toml")
             and "__pycache__" not in p.parts and p.name != "test_layout_names.py"]
    files += list((root / "paper").glob("*.tex")) + list((root / "paper" / "book").rglob("*.tex"))
    files += [root / "HOW-IT-WAS-MADE.md", root / "docs" / "SITE-NAV.md"]
    return [p for p in files if p.exists()]


@expected_failure("one use left (run 2759): the cosmology chapter's title and public address, 'the world as a whole' "
                  "(paper/book/cosmology-the-world-as-a-whole, registry/chapters.json, urls.json), renamed with a redirect")
def test_no_retired_name_in_code_or_text() -> None:
    """No word 'plate', 'holon net' or 'world' in any module, identifier, docstring, comment, test, config,
    paper/*.tex (the book's sections too), HOW-IT-WAS-MADE.md or the hand-written docs (docs/MAP*.md, SPINE-INDEX.md,
    ESTABLISHED.md and PREMISES.md are generated from the registry, its history, and are not scanned)."""
    root = PKG.parents[2]
    hits = {str(p.relative_to(root)): n for p in _scanned()
            if (n := _retired_hits(p.read_text(encoding="utf-8", errors="ignore")))}
    assert not hits, f"{len(hits)} files, {sum(hits.values())} uses: {sorted(hits)[:8]}"


@expected_failure("one folder left (run 2759): paper/book/cosmology-the-world-as-a-whole, the chapter's public address")
def test_no_retired_name_in_a_file_name() -> None:
    """No file or folder of the package, the papers or the book is named with 'plate', 'holon net' or 'world'."""
    root = PKG.parents[2]
    paths = [p for p in PKG.rglob("*") if "__pycache__" not in p.parts]
    paths += list((root / "paper").glob("*.tex")) + list((root / "paper" / "book").rglob("*"))
    hits = [str(p.relative_to(root)) for p in paths if _retired_hits(p.name)]
    assert not hits, f"{len(hits)} paths: {hits[:8]}"


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
