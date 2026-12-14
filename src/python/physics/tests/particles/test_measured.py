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
    """The PDG's energy units, read into MeV, are the named units of physics.si, to the last bit. (The table stays
    on the machine's side and reads no links: the sides forbid it; the test holds the two together.)"""
    from physics import si
    assert M.TO_MEV == {u: si.convert(1, u, "MeV") for u in M.TO_MEV}


def test_the_neutrino_mixing_is_read_with_its_errors() -> None:
    """run 2574: the PDG's neutrino mixing (node S067): the three angles as sin^2, the two mass-squared splittings in
    eV^2 and the CP phase in units of pi, each a Measured with both errors, none a limit; the angles are shares between
    nothing and one, the solar splitting smaller than the atmospheric one. theta_23 and Delta m^2_32 are fitted once
    per mass ordering (the PDG gives both, the inverted first): the reader takes the ordering asked for, and
    Delta m^2_32 has the ordering's sign."""
    for ordering in ("normal", "inverted"):
        p = M.pmns(ordering)
        assert set(p) == {"sin2_theta12", "sin2_theta23", "sin2_theta13", "dm2_21", "dm2_32", "delta_cp"}
        assert {m.pdgid for m in p.values()} == {"S067P12", "S067P23", "S067P13", "S067DM3", "S067DM1", "S067DEL"}
        for m in p.values():
            assert not m.is_limit and m.error_positive and m.error_negative, m
        for k in ("sin2_theta12", "sin2_theta23", "sin2_theta13"):
            assert 0 < p[k].value < 1 and p[k].unit == "", p[k]
        assert p["dm2_21"].unit == p["dm2_32"].unit == "eV**2" and 0 < p["dm2_21"].value < abs(p["dm2_32"].value)
        assert p["delta_cp"].unit == "pi rad"
    normal, inverted = M.pmns("normal"), M.pmns("inverted")
    assert normal["dm2_32"].value > 0 > inverted["dm2_32"].value
    assert normal["sin2_theta23"].value != inverted["sin2_theta23"].value
    assert normal["sin2_theta12"] == inverted["sin2_theta12"]


def test_every_pdg_value_is_kept_with_its_comment() -> None:
    """run 2574: the summary table keeps the PDG's first value of a property; the nodes whose properties carry more
    than one (registry/data/pdg_all_values.csv, fetch_pdg.py --all-values) keep every value with the PDG's comment,
    the first the same as the summary table's."""
    vs = M.values("S067DM1")
    assert len(vs) == 2 and {("normal" in c, "inverted" in c) for c, _ in vs} == {(True, False), (False, True)}
    assert vs[0][1].value == M.value("S067DM1").value
    assert len(M.values("S067P12")) == 1


def test_the_ckm_magnitudes_the_pdg_summaries_carry() -> None:
    """run 2574: the PDG's summary tables carry two CKM magnitudes on their own, |V_cb| (node S052, from
    B_s -> D_s* mu nu) and |V_tb| (the top's |f_LV V_tb|, Q007A02, f_LV = 1 in the standard model); the other seven
    and the Wolfenstein parameters are in the PDG's review, which its REST service does not serve: None in the matrix.
    Each present entry is a share of one with both errors, not a limit."""
    V = M.ckm()
    assert len(V) == 3 and all(len(row) == 3 for row in V)
    present = {(i, j): V[i][j].pdgid for i in range(3) for j in range(3) if V[i][j] is not None}
    assert present == {(1, 2): "S052A00", (2, 2): "Q007A02"}
    for i, j in present:
        m = V[i][j]
        assert 0 < m.value <= 1 + m.error_positive and not m.is_limit and m.error_positive and m.error_negative, m
    assert V[1][2].value < V[2][2].value


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
