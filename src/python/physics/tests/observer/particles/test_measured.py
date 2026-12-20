"""The measured particles (PDG summaries, registry/data/pdg_summaries.csv, fetched by registry/data/fetch_pdg.py; and the
PDG review's tables, registry/data/pdg_review_2024.csv, run 2580): the standard model's data set, read in one place.
Measured values are the screen's targets, never inputs to the machine."""
from __future__ import annotations

import math
import sys

from physics.data import pdg as M

STANDARD_MODEL = {"S003": "e", "S004": "mu", "S035": "tau", "S043": "W", "S044": "Z", "S126": "H",
                  "Q001": "d", "Q002": "u", "Q003": "s", "Q004": "c", "Q005": "b", "Q007": "t"}
HADRONS = {"S016": "p", "S017": "n", "S008": "pi+-", "S009": "pi0"}


def test_the_standard_model_is_in_the_table() -> None:
    """Every quark, lepton and boson of the standard model with a measured mass, and the nucleons and pions; masses in
    MeV whatever unit the PDG gives. The reader picks the right rows: the electron's, the proton's and the neutron's
    mass agree with CODATA's energy equivalents (a second source) within the PDG's own error."""
    from physics.data import codata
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
    """The PDG's energy units, read into MeV, are the named units of physics.observer.si, to the last bit. (The table stays
    on the machine's side and reads no links: the sides forbid it; the test holds the two together.)"""
    from physics.observer import si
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


REVIEW_NAMES = {   # run 2580: what was taken from the 2024 Review (registry/data/pdg_review_2024.csv)
    "ckm fit": {f"V_{u}{d}_fit" for u in "uct" for d in "dsb"} | {"lambda", "A", "rho_bar", "eta_bar", "J", "delta"},
    "ckm direct": {f"V_{u}{d}_direct" for u in "uct" for d in "dsb"},
    "unitarity": {"first_row_direct", "second_row_direct", "first_column_direct", "second_column_direct"},
    "couplings": {"alpha_s_mz", "alpha_s_mz_ew_fit", "G_F", "inverse_alpha_msbar_mz", "delta_alpha_had5_mz",
                  "delta_alpha_msbar_minus_onshell", "sin2_theta_w_msbar_mz", "sin2_theta_w_onshell",
                  "sin2_theta_eff_lepton", "inverse_alpha_msbar_mz_2022", "sin2_theta_w_msbar_mz_2022",
                  "inverse_alpha_onshell_mz_lep"},
    "new physics": {"rho_0"},   # run 2744: the electroweak review, eq. 10.87a
}


def _sigma(m: M.Measured) -> float:
    """the larger of the two errors (a one-sigma bound that covers both sides)"""
    return max(m.error_positive, m.error_negative)


def test_the_review_reader_reads_the_table_as_written() -> None:
    """run 2580: review(name) is the row of registry/data/pdg_review_2024.csv (taken by hand from the 2024 Review of
    Particle Physics, each row with its review, section, equation, page and the sentence it comes from), the value and
    both errors the printed digits times the printed power of ten, never a limit; one edition; the names unique and the
    ones asked for all there. ckm_review('fit') and ckm_review('direct') are the same rows as 3 x 3 matrices."""
    rows = M.review_rows()
    names = [r["name"] for r in rows]
    assert len(names) == len(set(names)) and set(names) == set().union(*REVIEW_NAMES.values())
    assert {r["edition"] for r in rows} == {M.REVIEW_EDITION}
    for r in rows:
        m, p = M.review(r["name"]), r["power_of_ten"]
        assert m.value == float(f"{r['value']}e{p}") and m.error_positive == float(f"{r['error_positive']}e{p}")
        assert m.error_negative == float(f"{r['error_negative']}e{p}") and m.error_positive > 0 and m.error_negative > 0
        assert not m.is_limit and m.pdgid == r["name"] and r["page"].isdigit() and r["section"] and r["where"], r
        assert M.review_row(r["name"]) == r
    for which in ("fit", "direct"):
        V = M.ckm_review(which)
        assert [[m.pdgid for m in row] for row in V] == [[f"V_{u}{d}_{which}" for d in "dsb"] for u in "uct"]
        assert all(0 < m.value <= 1 + m.error_positive for row in V for m in row)
    try:
        M.ckm_review("summary")
        raise AssertionError("ckm_review takes 'fit' or 'direct'")
    except ValueError:
        pass


def test_the_global_fit_is_unitary_within_its_errors() -> None:
    """run 2580: the review's global fit (12.27) imposes three-generation unitarity: every row and column of |V_ij|^2
    adds to one within the error carried through from the magnitudes, sigma(sum) = sqrt(sum (2 |V| sigma_V)^2). The first
    row, |V_ud|^2 + |V_us|^2 + |V_ub|^2 = 1, is the one the direct determinations strain."""
    V = M.ckm_review("fit")
    lines = [V[i] for i in range(3)] + [[V[i][j] for i in range(3)] for j in range(3)]
    for line in lines:
        s = sum(m.value ** 2 for m in line)
        err = math.sqrt(sum((2 * m.value * _sigma(m)) ** 2 for m in line))
        assert abs(s - 1) <= err, ([m.pdgid for m in line], s, err)


def test_the_direct_determinations_give_the_review_s_unitarity_sums() -> None:
    """run 2580: the review's checks of unitarity from the direct determinations (sec. 12.4): each sum recomputed from
    the direct |V_ij| (12.7)-(12.13) lands within the stated error of the stated sum; the first row falls short of one
    by more than twice its error, the review's 2.3 sigma tension."""
    D = M.ckm_review("direct")
    sums = {"first_row_direct": D[0], "second_row_direct": D[1],
            "first_column_direct": [D[i][0] for i in range(3)], "second_column_direct": [D[i][1] for i in range(3)]}
    for name, line in sums.items():
        stated, s = M.review(name), sum(m.value ** 2 for m in line)
        assert abs(s - stated.value) <= _sigma(stated), (name, s, stated.value)
    row = M.review("first_row_direct")
    assert (1 - row.value) / _sigma(row) > 2


def test_lambda_is_the_cabibbo_magnitude() -> None:
    """run 2580: by the review's definition (12.4), lambda = s_12 = |V_us|/sqrt(|V_ud|^2 + |V_us|^2): from the fit's
    magnitudes it is the fit's lambda within its error (the review prints the same digits for both), and the direct
    |V_us| (12.8) agrees with it within the two errors added in quadrature."""
    V, lam, d = M.ckm_review("fit"), M.review("lambda"), M.review("V_us_direct")
    s12 = V[0][1].value / math.hypot(V[0][0].value, V[0][1].value)
    assert abs(s12 - lam.value) <= _sigma(lam)
    assert lam.value == V[0][1].value
    assert abs(lam.value - d.value) <= math.hypot(_sigma(lam), _sigma(d))


def test_the_wolfenstein_parameters_rebuild_the_fit() -> None:
    """run 2580: the four Wolfenstein parameters (12.26), put through the review's own definitions (12.4)
    s_12 = lambda, s_23 = A lambda^2, s_13 e^{i delta} = A lambda^3 (rho-bar + i eta-bar) sqrt(1 - A^2 lambda^4) /
    (sqrt(1 - lambda^2) [1 - A^2 lambda^4 (rho-bar + i eta-bar)]) and the standard parametrization (12.3), give every one
    of the nine fitted magnitudes (12.27) within its error, the Jarlskog J = Im(V_us V_cb V_ub* V_cs*) within its error,
    and delta (12.28) within its error."""
    import cmath
    lam, A, rb, eb = (M.review(k).value for k in ("lambda", "A", "rho_bar", "eta_bar"))
    z = complex(rb, eb)
    s13e = A * lam ** 3 * z * math.sqrt(1 - A ** 2 * lam ** 4) / (math.sqrt(1 - lam ** 2) * (1 - A ** 2 * lam ** 4 * z))
    s12, s23, s13, delta = lam, A * lam ** 2, abs(s13e), cmath.phase(s13e)
    c12, c23, c13 = (math.sqrt(1 - s * s) for s in (s12, s23, s13))
    e = cmath.exp(1j * delta)
    V = [[c12 * c13, s12 * c13, s13 / e],
         [-s12 * c23 - c12 * s23 * s13 * e, c12 * c23 - s12 * s23 * s13 * e, s23 * c13],
         [s12 * s23 - c12 * c23 * s13 * e, -c12 * s23 - s12 * c23 * s13 * e, c23 * c13]]
    fit = M.ckm_review("fit")
    for i in range(3):
        for j in range(3):
            assert abs(abs(V[i][j]) - fit[i][j].value) <= _sigma(fit[i][j]), (i, j, abs(V[i][j]), fit[i][j])
    J = (V[0][1] * V[1][2] * V[0][2].conjugate() * V[1][1].conjugate()).imag
    assert abs(J - M.review("J").value) <= _sigma(M.review("J"))
    assert abs(delta - M.review("delta").value) <= _sigma(M.review("delta"))


def test_the_couplings_of_the_review_meet_their_second_sources() -> None:
    """run 2580: the review's Fermi constant (10.8) is CODATA's within the two errors; the strong coupling's chronons
    average (9.25) and the electroweak fit's alpha_s(M_Z) (Table 10.8) agree within the two errors; the on-shell
    1/alpha(M_Z), built from the MS-bar 1/alpha-hat(M_Z) and the review's shift between the schemes (10.13),
    1/alpha = 1/alpha-hat + (Delta alpha-hat - Delta alpha)/alpha(0), lands within the error of the on-shell value the
    LEP fits took as input (Z boson review); the MS-bar values lie below it. The weak angle in its three schemes: the
    on-shell s_W^2 below the MS-bar s-hat_Z^2 below the effective leptonic one; the earlier edition's MS-bar pair
    (quoted in the review of grand unified theories, (93.4), (93.5)) is a second MS-bar reading."""
    from physics.data import codata
    g, (c, dc, unit) = M.review("G_F"), codata.value("Fermi coupling constant")
    assert unit == "GeV^-2" and g.unit == "GeV**-2" and abs(g.value - c) <= math.hypot(_sigma(g), dc)
    a, b = M.review("alpha_s_mz"), M.review("alpha_s_mz_ew_fit")
    assert abs(a.value - b.value) <= math.hypot(_sigma(a), _sigma(b))
    inv0 = codata.value("inverse fine-structure constant")[0]
    hat, shift, lep = (M.review(k) for k in ("inverse_alpha_msbar_mz", "delta_alpha_msbar_minus_onshell",
                                              "inverse_alpha_onshell_mz_lep"))
    onshell = hat.value + shift.value * inv0
    assert abs(onshell - lep.value) <= _sigma(lep)
    assert hat.value < lep.value and M.review("inverse_alpha_msbar_mz_2022").value < lep.value
    sw = [M.review(k).value for k in ("sin2_theta_w_onshell", "sin2_theta_w_msbar_mz", "sin2_theta_eff_lepton")]
    assert sw == sorted(sw)
    assert {M.review_row(k)["scheme"] for k in ("inverse_alpha_msbar_mz", "inverse_alpha_msbar_mz_2022",
                                                "sin2_theta_w_msbar_mz", "sin2_theta_w_msbar_mz_2022")} == {"MS-bar"}


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
