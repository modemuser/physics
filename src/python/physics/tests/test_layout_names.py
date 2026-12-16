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


@expected_failure("no machine.holon yet: E8 is used straight from physics.e8")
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


@expected_failure("the screen's modules carry several names (screen, holons, plate, holon_meetings, meeting_plate)")
def test_one_name_for_the_screen() -> None:
    """No module named holons, holon_net, plate or meeting_plate anywhere in the package; the screen lives in
    modem/screen/."""
    names = {p.stem for p in PKG.rglob("*.py") if "tests" not in p.parts}
    assert not names & {"holons", "holon_net", "plate", "meeting_plate", "holon_meetings"}
    assert (PKG / "modem" / "screen" / "__init__.py").exists()


_RETIRED = re.compile(r"\bplates?\b|\bholon[ _-]?nets?\b", re.I)


@expected_failure("the retired names 'plate' and 'holon net' are still used in the package and the papers")
def test_no_retired_name_in_code_or_text() -> None:
    """No word 'plate' or 'holon net' in any module, docstring, test, config or paper/*.tex (the book's sections too);
    'template' and the like are other words."""
    root = PKG.parents[2]
    files = [p for p in PKG.rglob("*.py") if p.name != "test_layout_names.py"]
    files += list((root / "paper").glob("*.tex")) + list((root / "paper" / "book").rglob("*.tex"))
    hits = [str(p.relative_to(root)) for p in files if _RETIRED.search(p.read_text(encoding="utf-8", errors="ignore"))]
    assert not hits, f"{len(hits)} files: {hits[:8]}"


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
