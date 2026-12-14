"""The measured particles (PDG summaries, registry/data/pdg_summaries.csv, fetched by registry/data/fetch_pdg.py): the
standard model's data set, read in one place. Measured values are the screen's targets, never inputs to the machine."""
from __future__ import annotations

import sys

from physics.particles import measured as M

STANDARD_MODEL = {"S003": "e", "S004": "mu", "S035": "tau", "S043": "W", "S044": "Z", "S126": "H",
                  "Q001": "d", "Q002": "u", "Q003": "s", "Q004": "c", "Q005": "b", "Q007": "t"}
HADRONS = {"S016": "p", "S017": "n", "S008": "pi+-", "S009": "pi0"}


def test_the_standard_model_is_in_the_table() -> None:
    """Every quark, lepton and boson of the standard model with a measured mass, and the nucleons and pions; masses in
    MeV whatever unit the PDG gives. The reader picks the right rows: the electron's, the proton's and the neutron's
    mass agree with CODATA's energy equivalents (a second source) within the PDG's own error."""
    from physics import codata
    for pid in {**STANDARD_MODEL, **HADRONS}:
        m = M.mass(pid)
        assert m.value > 0 and m.unit == "MeV", (pid, m)
    for pid, name in (("S003", "electron"), ("S016", "proton"), ("S017", "neutron")):
        m, (c, _, unit) = M.mass(pid), codata.value(f"{name} mass energy equivalent in MeV")
        assert unit == "MeV" and abs(m.value - c) <= m.error_positive, (pid, m.value, c)
    assert 80000 < M.mass("S043").value < 81000 and 91000 < M.mass("S044").value < 92000
    assert 172000 < M.mass("Q007").value < 174000


def test_the_table_is_large_and_kept_whole() -> None:
    """Hundreds of particles, thousands of properties, one edition; limits kept as limits."""
    rows = M.summaries()
    assert len({r["particle_id"] for r in rows}) > 200 and len(rows) > 2000
    assert len({r["edition"] for r in rows}) == 1
    assert any(r["is_limit"] for r in rows)


def test_the_pdg_units_are_the_named_units() -> None:
    """The PDG's energy units, read into MeV, are the named units of physics.links, to the last bit. (The table stays
    on the machine's side and reads no links: the sides forbid it; the test holds the two together.)"""
    from physics import links
    assert M.TO_MEV == {u: links.convert(1, u, "MeV") for u in M.TO_MEV}


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
