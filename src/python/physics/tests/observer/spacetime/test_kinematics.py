"""The kinematical algebras and the cube's axes as three points (observer.spacetime.kinematics, run 2546). Exact (sympy)."""
from __future__ import annotations

import sys

import sympy as sp

from physics.observer.spacetime import kinematics as Kn


def test_jacobi_fixes_the_two_rotation_brackets_and_forbids_nothing() -> None:
    """Jacobi on the ten generators fixes [K,K] and [P,P] from the three others: alpha = -beta gamma,
    eps = -beta delta, and holds for every (beta, gamma, delta)."""
    a, e = Kn.jacobi_fixes()
    b, g, d = Kn.BETA, Kn.GAMMA, Kn.DELTA
    assert sp.simplify(a + b * g) == 0 and sp.simplify(e + b * d) == 0
    for p in Kn.patterns():
        assert Kn.jacobi_defects(Kn.table(*Kn.full(*p))) == [], p


def test_the_one_plus_one_part_closes_and_parity_and_time_reversal_are_automorphisms() -> None:
    for p in Kn.patterns():
        t = Kn.table(*Kn.full(*p))
        assert Kn.closes(t, ("K1", "P1", "H"))
        for flip in (("K", "P"), ("K", "H")):
            assert Kn.is_automorphism(t, {x: -1 for x in Kn.GENERATORS if x[0] in flip})


def test_de_sitter_and_anti_de_sitter_from_five_by_five_matrices() -> None:
    """so(4,1) and so(3,2) as so(g), g = diag(+-1, -1, 1, 1, 1): all three brackets nonzero, boosts non-compact."""
    ds, ads = Kn.cayley_klein(1, -1, 1), Kn.cayley_klein(-1, -1, 1)
    assert Kn.name(*ds[1:4]) == "de Sitter" and Kn.name(*ads[1:4]) == "anti de Sitter"
    for p in (ds, ads):
        assert Kn.jacobi_defects(Kn.table(*p)) == []
        assert p[0] == -p[1] * p[2] and p[4] == -p[1] * p[3]
    assert Kn.name(*Kn.cayley_klein(1, 1, 1)[1:4]) is None, "so(5): compact boosts, not a kinematics"


def test_exactly_eleven_kinematics() -> None:
    """27 patterns of (beta, gamma, delta) in {-1, 0, 1}: 14 classes up to rescaling, 11 with non-compact boosts."""
    classes = {Kn.kind(*p) for p in Kn.patterns()}
    assert len(classes) == 14
    eleven = {Kn.kind(*p) for p in Kn.patterns() if Kn.boosts_noncompact(*p)}
    assert len(eleven) == 11
    assert sorted(Kn.name(*Kn.REPRESENTATIVE[k]) for k in eleven) == sorted(Kn.ELEVEN)
    assert sorted(Kn.ELEVEN) == sorted(["de Sitter", "anti de Sitter", "Poincare", "Newton-Hooke expanding",
                                        "Newton-Hooke oscillating", "para-Poincare (dS)", "para-Poincare (AdS)",
                                        "Galilei", "Carroll", "para-Galilei", "static"])


def test_the_contraction_cube_on_ds_and_ads_gives_the_eleven() -> None:
    """Three contractions (space-time, speed-space, speed-time) on dS and AdS: 16 vertices, exactly the 11."""
    got = {}
    for sigma in (1, -1):
        p = Kn.cayley_klein(sigma, -1, 1)
        for v in Kn.CUBE_VERTICES:
            q = Kn.contract(p, v)
            assert Kn.jacobi_defects(Kn.table(*q)) == []
            got[(sigma, v)] = Kn.name(*q[1:4])
    assert len(got) == 16 and sorted(set(got.values())) == sorted(Kn.ELEVEN)
    assert got[(1, (0, 0, 0))] == "de Sitter" and got[(1, (1, 0, 0))] == "Poincare"
    assert got[(1, (1, 1, 0))] == "Galilei" and got[(1, (1, 0, 1))] == "Carroll" and got[(1, (1, 1, 1))] == "static"
    assert got[(1, (0, 1, 1))] == got[(-1, (0, 1, 1))] == "para-Galilei"


def test_the_c_axis_carroll_lorentz_galilei() -> None:
    """In physical units x = gamma/beta = c^2; c -> 0 (Carroll boost b = v/c^2 fixed) and c -> infinity (v fixed)."""
    c = sp.symbols("c", positive=True)
    flat = Kn.physical(c, sp.oo, 1)
    assert sp.simplify(flat[2] / flat[1] - c**2) == 0
    axis = Kn.c_axis()
    assert axis["flat"] == {0: "Carroll", 1: "Poincare", sp.oo: "Galilei"}
    assert axis["dS"] == {0: "para-Poincare (dS)", 1: "de Sitter", sp.oo: "Newton-Hooke expanding"}
    assert axis["AdS"] == {0: "para-Poincare (AdS)", 1: "anti de Sitter", sp.oo: "Newton-Hooke oscillating"}
    # dS's time translations expand ((ad H)^2 = -gamma delta > 0), AdS's oscillate; Newton-Hooke inherits the sign
    for n, s in (("de Sitter", 1), ("Newton-Hooke expanding", 1), ("anti de Sitter", -1), ("Newton-Hooke oscillating", -1)):
        assert Kn.time_square(*Kn.REPRESENTATIVE[Kn.KIND_OF[n]]) == s, n
    # the three points are the three nonzero vectors (beta, gamma) of F2^2
    assert sorted(Kn.f2_point(n) for n in axis["flat"].values()) == [(0, 1), (1, 0), (1, 1)]


def test_x_to_one_over_x_is_the_swap_of_time_and_space() -> None:
    """In 1+1 the swap H <-> P is an exact isomorphism to (gamma, beta, -delta): it sends the family at c to the
    Carroll-normalised family at 1/c, Galilei to Carroll; on the modem u -> -u."""
    for p in Kn.patterns():
        assert Kn.swap_is_isomorphism(*p)
    c, R = sp.symbols("c R", positive=True)
    for sigma in (1, -1):
        sw = Kn.swap(*Kn.physical(c, R, sigma)[1:4])
        car = Kn.physical(1 / c, R / c, -sigma, "b")[1:4]
        assert all(sp.simplify(s - t) == 0 for s, t in zip(sw, car)), (sw, car)
    assert Kn.DUALITY == {"Galilei": "Carroll", "Carroll": "Galilei", "Poincare": "Poincare",
                          "de Sitter": "anti de Sitter", "anti de Sitter": "de Sitter",
                          "Newton-Hooke expanding": "para-Poincare (AdS)", "para-Poincare (AdS)": "Newton-Hooke expanding",
                          "Newton-Hooke oscillating": "para-Poincare (dS)", "para-Poincare (dS)": "Newton-Hooke oscillating",
                          "para-Galilei": "para-Galilei", "static": "static"}
    x = sp.symbols("x", positive=True)
    assert sp.simplify(Kn.u_of_x(1 / x) + Kn.u_of_x(x)) == 0
    assert [Kn.u_of_x(v) for v in (0, 1, sp.oo)] == [-1, 0, 1]


def test_in_three_plus_one_carroll_is_galilei_transposed_not_isomorphic() -> None:
    """Carroll has H central, Galilei no centre: not isomorphic in 3+1. Carroll's boost acts on (H, P) by the transpose
    of Galilei's (the contragredient, up to the sign of H, which time reversal flips). In 1+1 both have a centre of
    dimension one."""
    c = sp.symbols("c", positive=True)
    gal = Kn.table(*[sp.limit(v, c, sp.oo) for v in Kn.physical(c, sp.oo, 1)])
    car = Kn.table(*[sp.limit(v, c, 0) for v in Kn.physical(c, sp.oo, 1, "b")])
    poi = Kn.table(*Kn.physical(1, sp.oo, 1))
    assert (Kn.centre_dim(gal), Kn.centre_dim(car), Kn.centre_dim(poi)) == (0, 1, 0)
    assert (Kn.centre_dim(gal, Kn.ONE_PLUS_ONE), Kn.centre_dim(car, Kn.ONE_PLUS_ONE),
            Kn.centre_dim(poi, Kn.ONE_PLUS_ONE)) == (1, 1, 0)
    for i in (1, 2, 3):
        assert Kn.boost_on_translations(car, i) == Kn.boost_on_translations(gal, i).T != sp.zeros(4, 4)


def test_x_to_one_minus_x_has_no_algebra() -> None:
    """Carroll <-> Poincare with Galilei fixed: no isomorphism (centres 1 and 0, in 1+1 and in 3+1), and a contraction
    runs one way: no vertex of the cube contracts Carroll back to Poincare."""
    car = Kn.REPRESENTATIVE[Kn.KIND_OF["Carroll"]]
    assert all(Kn.name(*Kn.contract(Kn.full(*car), v)[1:4]) in ("Carroll", "static") for v in Kn.CUBE_VERTICES)


def test_the_curvature_axis_has_three_signs_not_three_sizes() -> None:
    """Only the sign of 1/R^2 is invariant: dS, flat, AdS. In units R -> 0 has no limit; with the translations in
    units of R^n both ends give the same two algebras, de Sitter and Poincare."""
    R = sp.symbols("R", positive=True)
    assert Kn.name(*Kn.physical(1, 1, 1)[1:4]) == Kn.name(*Kn.physical(1, sp.Rational(1, 7), 1)[1:4]) == "de Sitter"
    assert not all(sp.limit(v, R, 0, "+").is_finite for v in Kn.physical(1, R, 1))
    assert Kn.r_limits(0) == Kn.r_limits(sp.oo) == {"de Sitter", "Poincare"}
    assert Kn.R_AXIS == {-1: "anti de Sitter", 0: "Poincare", 1: "de Sitter"}


def test_the_limits_of_the_constants_are_marked() -> None:
    """Every entry of the table at 0 and infinity for c, R, hbar, G, k_B says computed, literature (checked or from
    memory) or open."""
    for const, ends in Kn.LIMITS.items():
        assert set(ends) == {0, sp.oo}, const
        for end, (what, status, source) in ends.items():
            assert status in ("computed", "literature, checked", "literature, from memory", "open"), (const, end)
            assert (source == "") == (status == "open"), (const, end)
    assert Kn.LIMITS["c"][0][1] == Kn.LIMITS["c"][sp.oo][1] == "computed"
    assert Kn.LIMITS["hbar"][sp.oo][1] == "open" and Kn.LIMITS["k_B"][sp.oo][1] == "open"


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
