"""Composites on the holon's sides (run 2575; physics.observer.particles.composites).

First the rule of composition: the sides (E_e, E_o) of a root are a quadratic form of the root, so on a root sum
alpha + beta = gamma they add only up to a cross term, and that cross term is a binding on every root triple. Then the
brackets that build X, W and the gluon. Then the hadrons as sets of quark roots under five compositions, compared
with the PDG (data.pdg). Exploring: a match is a guide; a target the package does not reach is a test that
states it, marked an expected failure (rule 14)."""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics.observer.particles import composites as C
from physics.tests.targets import expected_failure, run_module
from physics.observer import dictionary


# ------------------------------------------------------------------------------------------------ the rule

def test_sides_are_a_quadratic_form() -> None:
    """E_e and E_o are quadratic forms of the root (the day's bit at tick t is linear in the root): the form built on
    the eight basis vectors gives the sides of all 240 roots. So a root and its conjugate have the same sides
    (sides(-a) = sides(a)): the sides do not tell a particle from its antiparticle."""
    assert C.form_reproduces_sides()
    for p in C.P.all_particles():
        assert C.sides(p.root) == C.sides(p.conjugate().root)


def test_energy_spectrum_and_momentum_rank() -> None:
    """With E = E_e + E_o and D = E_e - E_o, the mass law m^2 = 4 E_e E_o = E^2 - D^2 reads E as an energy and D as a
    momentum. Against E8's own metric, E has eigenvalues 1, 6, 10, 15 on invariant spaces of dimension 1, 4, 2, 1
    (trace 60, so the mean E of a root is 15); D has rank 2."""
    assert C.energy_spectrum() == {1: 1, 6: 4, 10: 2, 15: 1}, C.energy_spectrum()
    assert C.momentum_rank() == 2
    for p in C.P.all_particles():
        e, o = C.sides(p.root)
        E, D = C.energy_momentum((e, o))
        assert C.mass_squared((e, o)) == E * E - D * D


def test_sides_do_not_add_on_root_sums_the_cross_term_binds() -> None:
    """Over all 6720 root sums alpha + beta = gamma: sides(gamma) = sides(alpha) + sides(beta) on 46 only (none more
    with the sides exchanged). On every one of the 6720 the energy of the defect sides(alpha) + sides(beta) -
    sides(gamma) is >= 0: fusing two roots into one releases energy (a binding), never takes it in; on 6660 it
    releases on both sides, on the 60 sums Q = X + e^c and Qbar = X + e one side takes in 2 while the other gives 4.
    So summing the parts' sides (the nuclei line's rule, CRY-NEW-295) is a choice: the invariant mass of free parts.
    The structure's own rule for a fused body is the sides of the summed vector."""
    c = C.census()
    assert c["root sums"] == 6720 and c["additive"] == 46 and c["additive exchanged"] == 0, c
    assert c["energy released"] == 6720 and c["binding on both sides"] == 6660, c
    assert {d for k, v in C.vertices().items() for d in v if min(d) < 0} == {(4, -2), (-2, 4)}
    assert {k for k, v in C.vertices().items() if any(min(d) < 0 for d in v)} == {("Q", "X", "e^c"), ("Qbar", "X", "e")}
    assert C.additive_vertices() == {("W", "L", "Lbar"), ("W", "X", "X"), ("ring", "e", "e^c")}


def test_what_x_w_and_the_gluon_are_made_of() -> None:
    """The brackets into X: a quark and a lepton (Q + e, L + d, and the conjugates Qbar + e^c, Lbar + d^c), two quarks
    (Q + u, Qbar + u^c), and W + X, gluon + X (a gauge root turning an X); never two leptons. Into W: L + Lbar and X + X with no binding, Q + Qbar bound by
    (4, 4). Into the gluon: Q + Qbar, u + u^c, d + d^c, X + X (bound on ONE side, by 10), gluon + gluon."""
    x = C.made_of("X")
    assert set(x) == {("L", "d"), ("Lbar", "d^c"), ("Q", "e"), ("Q", "u"), ("Qbar", "e^c"), ("Qbar", "u^c"),
                      ("W", "X"), ("X", "gluon")}, set(x)
    assert x[("Q", "e")] == {(8, 2), (2, 8)} and x[("L", "d")] == {(8, 6), (6, 8)} and x[("Q", "u")] == {(10, 6), (6, 10)}
    w = C.made_of("W")
    assert w == {("L", "Lbar"): {(0, 0)}, ("X", "X"): {(0, 0)}, ("Q", "Qbar"): {(4, 4)}}, w
    g = C.made_of("gluon")
    assert set(g) == {("Q", "Qbar"), ("u", "u^c"), ("d", "d^c"), ("X", "X"), ("gluon", "gluon")}, set(g)
    assert g[("X", "X")] == {(10, 0), (0, 10)}


def test_x_and_the_lepton_doublet_share_an_energy() -> None:
    """E(X) = E(L) = 15 and E(W) = 2 E(L): the X and the lepton doublet sit on one energy and differ in momentum only
    (|D| = 5 against 3); W is two of either with no binding."""
    k = C.kind_energy_momentum()
    assert k["X"][0] == k["L"][0] == k["Lbar"][0] and k["W"][0] == 2 * k["L"][0]
    assert abs(k["X"][1]) != abs(k["L"][1])


def test_isospin_is_the_sign_of_the_momentum_in_the_doublet() -> None:
    """On the 30 Q roots D = E_e - E_o = -2 T3 (up (9, 10), down (10, 9)); on Qbar, +2 T3. A doublet pair (u, d) of one
    colour on summed sides is balanced (E_e = E_o), and so is any set of left quarks with T3 = 0."""
    for p in dictionary.of("Q"):
        assert C.energy_momentum(C.sides(p.root))[1] == -2 * p.T3
    for p in dictionary.of("Qbar"):
        assert C.energy_momentum(C.sides(p.root))[1] == 2 * p.T3
    s = C.composite_sides("pi+", "parts", "left")
    assert s[0] == s[1]


def test_lepton_pairs_on_the_x_angle() -> None:
    """A guide for run 2570's lead. An electron's two hands summed as one vector, e_L (in L) + e_R (the root e), total
    charge -2: |u| = 1/3, the X's u and Koide's angle 2/9, on the 30 pairs on different ring places; |u| = 3/5 on the
    20 that share a place (the package's family convention puts one family's L and e^c on a shared place). The mass
    term's own pair L + e^c (charge 0) gives 1/5 or 1/9. Of the quark pairs, Q + u reaches 1/3 only where the sum is
    an X root."""
    t = C.pair_u("L", "e")
    assert t[(1, False, Fraction(1, 3), Fraction(-2))] == 30 and t[(0, True, Fraction(3, 5), Fraction(-2))] == 20, t
    assert {k[2] for k in C.pair_u("L", "e^c")} == {Fraction(1, 5), Fraction(1, 9)}
    q = C.pair_u("Q", "u")
    assert {k[0] for k in q if k[2] == Fraction(1, 3)} == {-1}                 # a root sum: the X


# ------------------------------------------------------------------------------------------------ the hadrons

def test_hadrons_are_colourless_quark_sets() -> None:
    """Every hadron is built by hadrons.baryon / hadrons.meson (colourless, Pauli checked); three gluons of a colour
    cycle sum to the zero vector, so under the whole rule the owner's three gluons add nothing, under the parts rule
    they add (30, 30)."""
    assert C.gluon_cycle_vector() == (0,) * 8
    assert C.composite_sides("p", "parts", "left+gluons") == tuple(
        a + b for a, b in zip(C.composite_sides("p", "parts", "left"), (30, 30)))


def test_parts_rule_counts_quarks() -> None:
    """Parts, left quarks: E = 19 a quark for u, d and s alike, D = -2 T3, so m^2 = (19 n)^2 - (2 T3)^2. The proton is
    1.5 doublets, (28.5, 28.5), shifted by its isospin: (28, 29), u = -1/57. n = p exactly (the sides exchanged),
    Delta++ below p, every strange hadron equal to its non-strange partner, mesons at 2/3 of the baryons."""
    s = C.composite_sides("p", "parts", "left")
    assert s == (28, 29) and C.u_of(s) == Fraction(-1, 57)
    t = C.table("parts", "left")
    assert t["n"]["mass"] == t["p"]["mass"] and t["Delta++"]["mass"] < t["p"]["mass"]
    assert t["Lambda"]["mass"] == t["n"]["mass"] and t["K+"]["mass"] == t["pi+"]["mass"]
    assert math.isclose(t["pi+"]["mass"] / t["p"]["mass"], 2 / 3, rel_tol=1e-3)


def test_whole_rule() -> None:
    """The sides of the summed vector: the proton (24, 27), u = -1/17, bound by (4, 2) against its parts; Delta++
    (51, 60), heavier than its parts by (24, 30) and heavier than p + pi+ (it can fall to them); pi+ sums to the W
    root (15, 15); K0 to a ring root (6, 6); pi0, omega, phi (one flavour with its own antiquark) to the zero vector:
    massless. Independent of which ring places hold the two families."""
    t = C.table("whole", "left")
    assert t["p"]["sides"] == (24, 27) and t["p"]["u"] == Fraction(-1, 17)
    assert t["Delta++"]["sides"] == (51, 60)
    assert C.binding("p") == (4, 2) and C.binding("Delta++") == (-24, -30)
    p, pi = t["p"]["sides"], t["pi+"]["sides"]
    assert t["Delta++"]["sides"][0] > p[0] + pi[0] and t["Delta++"]["sides"][1] > p[1] + pi[1]
    assert C.summed_kind("pi+") == "W" and C.summed_kind("K0") == "ring"
    for n in ("pi0", "omega", "phi"):
        assert t[n]["mass"] == 0
    assert C.whole_place_independent()


def test_no_composite_lands_on_x_or_the_lepton_doublet() -> None:
    """|u| of every hadron under every composition: none at 1/3 (X) or 1/5 (L). Balanced (u = 0): pi+, K+ (every
    rule) and every hadron of right-handed quarks; the proton carries its isospin, never zero."""
    for rule, content in C.COMPOSITIONS:
        for name, row in C.table(rule, content).items():
            assert row["u"] not in (Fraction(1, 3), Fraction(-1, 3), Fraction(1, 5), Fraction(-1, 5)), (rule, name)
    for rule, content in C.COMPOSITIONS:
        if content != "right":
            assert C.table(rule, content)["p"]["u"] != 0


def test_spin_and_strangeness_are_not_on_the_sides() -> None:
    """Delta+ (uud) has the proton's content and omega the pi0's, so every rule on roots gives them the proton's and the
    pi0's mass (a fact of the package; their measured masses are in the target below). Spin is not in E8's roots
    (CRY-NEW-385). Under the parts rule the families carry one set of sides, so the strange quark weighs as the down:
    Lambda, Sigma+ and Xi0 weigh as the proton under the left-handed parts."""
    for rule, content in C.COMPOSITIONS:
        t = C.table(rule, content)
        delta_plus = C.sides_of(C.BARYON, (C.U, C.U, C.D_), rule, content)
        assert delta_plus == t["p"]["sides"] and C.mass(delta_plus) == t["p"]["mass"]
        assert t["omega"]["mass"] == t["pi0"]["mass"]
    cmp = C.compare("parts", "left")
    assert all(cmp[f"{h}/p"]["model"] == 1 for h in ("Lambda", "Sigma+", "Xi0"))


def test_the_compositions_give_these_ratios() -> None:
    """Five compositions x (9 mass ratios to the proton + 3 signs of a splitting) = 60 numbers of the package (that they
    are the PDG's is the target below). Under the left-handed parts the pion and the kaon weigh two thirds of the
    proton (0.66677), the Delta++ and the Omega- as the proton to a part in a thousand (0.99877), the neutron as the
    proton; with the owner's three gluons the pion and the kaon fall to 0.49574; with right-handed quarks the neutron is
    heavier than the proton by 1/19 and the K0 than the K+ by 1/13."""
    c = C.count()
    assert c["compositions"] == 5 and c["ratios tried"] == 45 and c["signs tried"] == 15, c
    left, gluons, right = C.compare("parts", "left"), C.compare("parts", "left+gluons"), C.compare("parts", "right")
    assert math.isclose(left["pi+/p"]["model"], 0.66677, abs_tol=10 ** -5) and left["K+/p"]["model"] == left["pi+/p"]["model"]
    assert math.isclose(left["Delta++/p"]["model"], 0.99877, abs_tol=10 ** -5) and left["n - p"]["model"] == 0
    assert math.isclose(gluons["K+/p"]["model"], 0.49574, abs_tol=10 ** -5)
    assert math.isclose(right["n - p"]["model"], 1 / 19, abs_tol=10 ** -9)
    assert math.isclose(right["K0 - K+"]["model"], 1 / 13, abs_tol=10 ** -9)


def _hadrons_today() -> str:
    c = C.count()
    best = C.closest_ratio()
    pion = min(abs(C.compare(r, c2)["pi+/p"]["rel"]) for r, c2 in C.COMPOSITIONS)
    np_ = C.compare("parts", "right")["n - p"]
    return (f"{c['ratios matched']} of {c['ratios tried']} mass ratios to the proton within 5 per cent of the PDG's "
            f"(closest {best[1]}/p at {100 * best[2]:+.1f} per cent, {best[0]}), {c['signs matched']} of "
            f"{c['signs tried']} signs of a splitting; the pion at best {100 * pion:.0f} per cent off; m_n/m_p - 1 "
            f"{np_['model']:.4f} against {np_['measured']:.6f}; Delta and omega at the proton's and the pi0's mass")


@expected_failure(_hadrons_today())
def test_target_the_hadron_masses_are_the_pdgs() -> None:
    """Target (PDG, data.pdg): under one composition every hadron's mass ratio to the proton (Delta++, Lambda,
    Sigma+, Xi0, Omega-, pi+, K+, omega, phi) lies within 5 per cent of the measured, and the n - p, pi+ - pi0 and
    K0 - K+ splittings have the measured sign."""
    assert any(all(v["match"] for v in C.compare(r, c).values()) for r, c in C.COMPOSITIONS)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
