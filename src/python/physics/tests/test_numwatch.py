"""The numbers watched (tools/numwatch.py, step 1 of the numbers plan, 15 Dec).

Two guards:
  - every named object of the package is used: a module-level UPPERCASE constant, a public name of the alphabet or a
    config Setting that nothing reads is a number nobody watches. The `names` mode of the tool builds the static graph
    name -> users; a name with no user fails, unless UNUSED_ALLOWED below says why it stays. An allowed name that is
    used again fails too, so the list stays honest.
  - the census rewriter changes no result: two small test modules run without the rewriter and with it (every numeric
    literal of physics.* rewritten to a counted call that returns the value unchanged) end each test the same, with the
    same message and the same printed output.

Run directly: python -m physics.tests.test_numwatch
"""
from __future__ import annotations

import importlib.util
import json
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[4]
TOOL = ROOT / "tools" / "numwatch.py"
CENSUS_MODULES = ("physics.tests.math.test_alphabet", "physics.tests.math.e8.test_first_numbers")

# name -> why it stays although nothing reads it (seeded 15 Dec with the names unused that day)
UNUSED_ALLOWED: dict[str, str] = {
    "observer.atoms.field.self_consistent.HARTREE_CM": "the Hartree energy per cm beside HARTREE_EV; no reader yet",
    "observer.sheets.cheatsheet.STOREY_LAYERS": "which layers sit at a storey; a comment still cites it, LAYERS_AT does the work",
    "math.cube.FRAME_AXES": "the names of the three frame axes, documentation of ON_FRAME_AXES beside it",
    "observer.dictionary.OUTPUTS": "every output label built at import; no reader yet",
    "observer.dictionary.NUCLEI": "the nuclei's names for the observer; no reader yet",
    "observer.dictionary.PACKAGE_HADRONS": "composites' short names for the observer; no reader yet",
    "observer.matter.white_dwarf.ATMOSPHERES": "the three atmospheres the cooling tables cover, documentation",
    "data.bedard2020.REFERENCE": "the table's citation, kept beside its data",
    "machine.holon.DAY": "the holon's day, the tick's own order; read by test_layout_names",
    "observer.sheets.machine_sheet.PARTS": "a test pointer the machine sheet no longer cites",
    "modem.screen.G5": "a fifth gamma table kept beside the four; no reader yet",
    "modem.screen.M_GRAM": "the metric's Gram table on the four links; no reader yet",
    "observer.particles.angle_guesses.PARTS": "the names of the guesses' parts; documentation only",
    "observer.particles.angle_guesses.READS": "the names of the guesses' reads; documentation only",
    "observer.particles.composites.CONTENTS": "the names of the contents; COMPOSITIONS beside it is what is read",
    "observer.particles.hand_pairing.SCALES": "the names of the two scales; documentation only",
    "observer.particles.koide_table.SECTORS": "the sectors' names; each table names its own",
    "observer.particles.mass_law_guesses.SECTORS": "the sectors' names; each table names its own",
    "observer.particles.pmns_turn.ZERO_TOL": "a tolerance no function reads; ENTRY is read instead",
    "observer.quantum.singlet.EZ": "unpacked with ONE, EX, EY from the chronon's units; only the third axis goes unread",
    "observer.spacetime.kinematics._IDX": "the index of the 5x5 coordinates of so(g); documentation only",
}


def _tool():
    spec = importlib.util.spec_from_file_location("numwatch_tool", TOOL)
    assert spec is not None and spec.loader is not None, TOOL
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_no_name_goes_unused_outside_the_allow_list() -> None:
    """The names mode finds no unused constant, alphabet name or Setting that the allow-list does not name, and every
    allowed name is still unused."""
    report = _tool().names_report()
    unused = set(report["unused"])
    new = sorted(unused - set(UNUSED_ALLOWED))
    stale = sorted(set(UNUSED_ALLOWED) - unused)
    msg = []
    if new:
        msg.append("unused, not in UNUSED_ALLOWED (use it, delete it, or allow it with a reason): "
                   + ", ".join(f"{n} ({report['names'][n]['file']}:{report['names'][n]['line']})" for n in new))
    if stale:
        msg.append("in UNUSED_ALLOWED but used now (remove from the list): " + ", ".join(stale))
    assert not msg, "\n".join(msg)


def test_the_census_rewriter_changes_no_result() -> None:
    """Two small test modules, run without the rewriter and with it: every test ends the same (mark, message, printed
    output), and the rewriter saw literals evaluated."""
    with tempfile.TemporaryDirectory() as d:
        r = subprocess.run([sys.executable, str(TOOL), "census", "--compare", "--quiet", "--out", d, *CENSUS_MODULES],
                           capture_output=True, text=True, timeout=900)
        assert r.returncode == 0, (r.stdout[-3000:], r.stderr[-3000:])
        data = json.loads((pathlib.Path(d) / "census.json").read_text())
    cmp = data["comparison"]
    assert cmp["compared"] > 0 and not cmp["missing"], cmp
    assert not cmp["differ"], cmp["differ"]
    s = data["summary"]
    assert s["sites_run"] > 0 and s["evaluations"] > 0, s


if __name__ == "__main__":
    for name in sorted(n for n in globals() if n.startswith("test_")):
        globals()[name]()
        print(f"ok  {name}")
