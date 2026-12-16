"""Tests for physics.math.kind: the two weights reproduce the tick's frame, the counts, charges and the drift."""
from __future__ import annotations

from collections import Counter
from fractions import Fraction

from physics.observer import dictionary
from physics.math import kind as P
from physics.machine import tick as TK
from physics.modem import day_sums
from physics.math.e8 import ROOTS
from physics.tests.targets import expected_failure, run_module


def test_every_root_has_a_name_and_the_counts_are_su5_x_su5() -> None:
    c = Counter(p.name for p in P.all_particles())
    assert c == {"Q": 30, "u^c": 15, "e^c": 5, "d^c": 30, "L": 20, "Qbar": 30, "u": 15, "e": 5, "d": 30, "Lbar": 20,
                 "gluon": 6, "W": 2, "X": 12, "ring": 20}
    reps = Counter((sum(p.force), sum(p.ring)) for p in P.all_particles())
    assert reps == {(2, 1): 50, (-1, 2): 50, (-2, -1): 50, (1, -2): 50, (0, 0): 40}


def test_charges_textbook_and_the_drift() -> None:
    for r in ROOTS:
        p = P.particle(r)
        assert p.charge == p.T3 + p.Y and p.conjugate().charge == -p.charge
        assert p.drift == day_sums.day_sum(r)
        assert p.conjugate().name != p.name or p.name in ("gluon", "W", "X", "ring")
    F = Fraction                                                       # the textbook hypercharges and isospins
    textbook = {"Q": (F(1, 6), {F(1, 2), F(-1, 2)}), "u^c": (F(-2, 3), {0}), "d^c": (F(1, 3), {0}),
                "L": (F(-1, 2), {F(1, 2), F(-1, 2)}), "e^c": (F(1), {0})}
    for name, (Y, T3s) in textbook.items():
        assert {p.Y for p in P.of(name)} == {Y} and {p.T3 for p in P.of(name)} == T3s
        assert {p.conjugate().name for p in P.of(name)} == {dictionary.CONJUGATE[name]}
    assert {p.charge for p in P.of("e")} == {F(-1)} and {p.charge for p in P.of("u")} == {F(2, 3)}


def test_one_family_of_the_ring() -> None:
    # a 10 at each of the five places; a 5b on each of the ten pairs
    assert sorted(p.places for p in P.of("e^c")) == [(a,) for a in range(5)]
    assert len({p.places for p in P.of("L")}) == 10 and all(len(p.places) == 2 for p in P.of("L"))
    for a in range(5):
        assert Counter(p.name for p in P.all_particles() if p.places == (a,) and sum(p.ring) == 1) == {"Q": 6, "u^c": 3, "e^c": 1}



def test_hand_from_the_z5_grading() -> None:
    """Run 2318: E8's Z5 grading by SU(5) x SU(5), g = 2 sum(force) mod 5, gives the hand: the sixteen kinds of one
    family (Q, u^c, e^c at g = -1; d^c, L at -2) are left, their conjugates right, the gauge roots and the ring 0."""
    from physics.math import kind as P
    left = {"Q", "u^c", "e^c", "d^c", "L"}
    for p in P.all_particles():
        want = 1 if p.name in left else (-1 if p.name in dictionary.CONJUGATE else 0)
        assert p.hand == want and p.conjugate().hand == -p.hand
    assert sum(p.hand == 1 for p in P.all_particles()) == 100


def test_pauli_by_structure() -> None:
    """Run 2319: every root with a hand occupies five modes at most once each (its weight's representative in {0,1}^5);
    left = 2 or 4 modes, right = 1 or 3: hand = (-1)^N. Two roots in the same mode state (same occupation, same hand,
    at any ring places) never add to a root: no meeting puts two in one state. (Occupations are representatives
    modulo (1,1,1,1,1): overlapping representatives, as Q + d^c -> Lbar, are not a double occupation.)"""
    from collections import Counter
    from physics.math import kind as P
    from physics.math.e8 import ROOTS
    from physics.math.kind import invariants as I
    ps = [p for p in P.all_particles() if p.hand != 0]
    for p in ps:
        I.check_pauli(p)
    assert Counter(sum(I.occupation(p)) for p in ps if p.hand == 1) == {2: 50, 4: 50}
    assert Counter(sum(I.occupation(p)) for p in ps if p.hand == -1) == {1: 50, 3: 50}
    rootset = set(ROOTS)
    for a in ps:
        for b in ps:
            if a is not b and a.hand == b.hand and I.occupation(a) == I.occupation(b):
                assert tuple(x + y for x, y in zip(a.root, b.root)) not in rootset


def test_confinement_asserts_and_integer_charges() -> None:
    """Run 2319: a single quark is never colourless (check_confined fires); every colourless set of quark roots and
    their conjugates, up to three, has an integer charge; three quarks are colourless only one per colour, a quark and
    an antiquark only of one colour."""
    from itertools import combinations_with_replacement
    from physics.math import kind as P
    from physics.math.kind import invariants as I
    qs = [p for p in P.all_particles() if p.name == "Q" and p.places == (0,)]
    qq = qs + [p.conjugate() for p in qs]
    for q in qq:
        try:
            I.check_confined([q])
            raise AssertionError("a lone quark passed")
        except AssertionError as e:
            assert "confinement" in str(e)
    for n in (2, 3):
        for c in combinations_with_replacement(qq, n):
            if I.is_colourless(c):
                assert I.charge(c).denominator == 1
                if n == 3 and all(p.hand == 1 for p in c):
                    assert sorted(p.colour.index(1) for p in c) == [0, 1, 2]


def test_hydrogen_is_neutral_and_a_family_cancels() -> None:
    """Run 2319: Q(uud) + Q(e) = 0 and Q(udd) = 0 exactly; over one family's fifteen kinds (distinct force weights of the
    left hand) the charges, the hypercharges and their cubes add to zero (the anomaly sums)."""
    from fractions import Fraction
    from physics.math import kind as P
    from physics.observer.particles import hadrons as H
    from physics.math.kind import invariants as I
    e = [p for p in P.all_particles() if p.name == "e"][0]
    assert H.baryon_charge(H.UP, H.UP, H.DOWN) + e.charge == 0 and H.baryon_charge(H.UP, H.DOWN, H.DOWN) == 0
    fam = {p.force: p for p in P.all_particles() if p.hand == 1}
    assert len(fam) == 15
    for k in (1, 3):
        assert sum((p.Y ** k for p in fam.values()), Fraction(0)) == 0
    assert I.charge(fam.values()) == 0


def test_every_corner_keeps_charge_and_colour() -> None:
    """Run 2320: with every root standing, corner_matrix checks every corner of E8 against the laws (charge kept,
    colour kept): none fires. A forged corner trips them."""
    from physics.math import kind as P
    from physics.math.e8 import ROOTS
    from physics.modem.screen import feynman as F
    from physics.math.kind import invariants as I
    F.corner_matrix(ROOTS)
    u = [p for p in P.all_particles() if p.name == "u"][0]
    e = [p for p in P.all_particles() if p.name == "e"][0]
    g = [p for p in P.all_particles() if p.name == "gluon"][0]
    for bad, args in ((I.check_charge_kept, (u, g, e)), (I.check_colour_kept, (e, g, e))):
        try:
            bad(*args)
            raise RuntimeError("a forged corner passed")
        except AssertionError:
            pass


def test_b_minus_l_is_a_cartan_charge() -> None:
    """Run 2320: on the four families leaving out a ring place k0, B - L is linear in the root (a Cartan direction:
    every bracket keeps it); B alone and L alone are not. Off the families: X roots +-2/3 (they change B, not B - L),
    gluon, W and ring roots away from k0 zero, ring roots touching k0 +-1 (the neutrino's partner, the sixteenth
    kind), and the L roots split: on pairs with k0 B - L = -1 (leptons), on pairs without k0 B - L = 0 (Higgs-like).
    Every set of standing roots the tick keeps (unions of S^6 orbits) holds both: the standing roots break B - L."""
    import numpy as np
    from fractions import Fraction as Fr
    from physics.math import kind as P
    ps = P.all_particles()
    for k0 in range(5):
        vals = {}
        for p in ps:
            vals.setdefault((p.name, k0 in p.places, p.charge), set()).add(P.b_minus_l(p, k0))
        assert vals[("X", False, Fr(-1, 3))] | vals[("X", False, Fr(1, 3))] | vals.get(("X", False, Fr(4, 3)), set()) | \
            vals.get(("X", False, Fr(-4, 3)), set()) <= {Fr(2, 3), Fr(-2, 3)}
        assert vals[("L", True, 0)] == {-1} and vals[("L", False, 0)] == {0}
        assert vals[("ring", True, 0)] == {1, -1} and vals[("ring", False, 0)] == {0}
    fam = [p for p in ps if P.in_family(p, 0)]
    A = np.array([p.root for p in fam], dtype=float)
    B = np.array([{"Q": 1 / 3, "u^c": -1 / 3, "d^c": -1 / 3}.get(p.name, 0.0) - {"Qbar": 1 / 3, "u": -1 / 3, "d": -1 / 3}.get(p.name, 0.0)
                  for p in fam])
    assert np.abs(A @ np.linalg.lstsq(A, B, rcond=None)[0] - B).max() > 0.1

def test_statistics_is_not_a_grading_of_the_bracket() -> None:
    """Run 2322: no nonzero Z2 grading g(a) = <c, a> mod 2 of E8's roots is even on all 40 handless roots (gluons, W, X,
    ring), so none makes the fermions odd: the handless roots span A4 + A4, of odd index 5 in E8. The hand is a Z5
    grading; the swap sign cannot come from it alone."""
    import itertools
    roots = [P.particle(r) for r in ROOTS]
    for c in itertools.product((0, 1), repeat=8):
        if any(c):
            g = [sum(ci * ai for ci, ai in zip(c, p.root)) % 2 for p in roots]
            assert any(gi for gi, p in zip(g, roots) if p.hand == 0)


def test_the_nucleons_own_light() -> None:
    """run 2380: the pair sums of the quark charges are 0 for uud and -1/3 for udd"""
    from fractions import Fraction
    from physics.observer.particles import hadrons as H
    assert H.own_light_pairs(H.UP, H.UP, H.DOWN) == 0 and H.own_light_pairs(H.UP, H.DOWN, H.DOWN) == Fraction(-1, 3)
    # run 2381: the quark roots as places: like quarks one step apart, unlike two; proton - neutron = 1/(3 sqrt2)
    import math
    d = H.own_light_by_roots(H.UP, H.UP, H.DOWN) - H.own_light_by_roots(H.UP, H.DOWN, H.DOWN)
    assert abs(d - 1 / (3 * math.sqrt(2))) < 1e-12


def test_the_down_up_step_in_the_machine() -> None:
    """run 2382: under the standing doublets, at ring mode k = 0 the electron and the down quark (three colours) share one
    mass and the up quark (three colours) is massless; one quark changes, so the step is m_e - light/(3 sqrt2)"""
    import math
    import numpy as np
    from physics.observer.particles import masses as M, hadrons as H
    dbl, tabs = M.standing_doublets(), M.mass_tables()
    Dd, Du = M.standing_day(dbl["H_d"]), M.standing_day(dbl["H_u"])
    at0 = lambda D, key: sorted(round(m.m, 9) for m in M.masses_by_mode(D, *tabs[key]) if m.k_left == 0 and m.k_right == 0)
    e, d, u = at0(Dd, "e|L"), at0(Dd, "d|Qd"), at0(Du, "u|Qu")
    assert len(e) == 1 and d == e * 3 and len(u) == 3 and max(u) < 1e-9
    assert abs(H.neutron_proton_step(1.0, 1.0) - (1 - 1 / (3 * math.sqrt(2)))) < 1e-12  # one quark changes (CRY-NEW-171)


# ---- the number of light neutrinos (the Z's invisible width) ----------------------------------------------------------

def _neutral_doublet_members(k0: int | None = 0) -> list[P.Particle]:
    """the neutral roots of the lepton doublet L: on the families that leave ring place k0 out (convention C1), or all of
    them (k0 None)"""
    return [p for p in P.of("L") if p.charge == 0 and (k0 is None or P.in_family(p, k0))]


def test_every_family_of_the_ring_holds_one_neutral_doublet_member() -> None:
    """The ring of five holds ten neutral L roots, one on each pair of places; the four families that leave a place k0
    out (convention C1) hold one each (facts of the package; the families' count is counts.FAMILIES, the clock of
    three)."""
    from physics.math import counts as C
    assert len(_neutral_doublet_members(None)) == 10
    for k0 in range(5):
        members = _neutral_doublet_members(k0)
        assert len(members) == 4 and all(k0 in p.places for p in members)
        assert len({p.places for p in members}) == 4
    assert C.FAMILIES == C.CLOCK_OF_THREE == 3


def test_the_z_couples_to_every_neutral_doublet_member_alike_and_not_to_the_ring() -> None:
    """Run 2701. g_Z = T3 - Q sin^2 theta_W (the hinge's angle): every neutral L root has Y = -1/2, T3 = +1/2 and
    g_Z = 1/2, the four of the families leaving a place out as the ten of the ring; the twenty ring roots have
    Y = T3 = 0 and g_Z = 0 (they are not seen by the Z)."""
    from fractions import Fraction as F
    from physics.observer.particles import masses as M, neutrino_table as N
    assert {(p.Y, p.T3, N.z_coupling(p)) for p in N.neutral_members(None)} == {(F(-1, 2), F(1, 2), F(1, 2))}
    assert len(N.neutral_members(None)) == 10 and len(N.neutral_members()) == 4
    ring = M.select(lambda p: p.name == "ring")
    assert len(ring) == 20 and {(p.Y, p.T3, N.z_coupling(p)) for p in ring} == {(0, 0, 0)}


def test_under_the_modems_projection_every_neutral_member_is_light() -> None:
    """Run 2701. The modem's mass m^2 = E^2 - p^2 = 4 E_e E_o depends on the name only: every neutral L root has
    E = 15, p = 3, m^2 = 216; the W root m^2 = 900 and m_Z^2 = m_W^2/cos^2 theta_W = 900 * 64/49. A pair fits under the
    Z, 4 * 216 = 864 < 57600/49 = 1175.5, so every Z-coupled member is light: the families hold 4, the ring 10, and the
    invisible width over one neutrino's is 4 (resp. 10)."""
    from fractions import Fraction as F
    from physics.observer.particles import neutrino_table as N
    assert {N.modem_mass_squared(p.root) for p in N.neutral_members(None)} == {216}
    assert N.modem_z_mass_squared() == F(900 * 64, 49)
    assert len(N.light_by_the_modem()) == 4 and len(N.light_by_the_modem(None)) == 10
    assert N.invisible_count(N.light_by_the_modem()) == 4 and N.invisible_count(N.light_by_the_modem(None)) == 10


def test_the_seesaws_light_states_come_in_pairs_and_ring_mode_zero_keeps_its_dirac_masses() -> None:
    """Run 2701. The ring seesaw (standing doublet + ring orbits at weight G, hand rule), the Z-weighted count
    N(mu) = |V_l^T P_L V_l|^2 of the states below mu. Ring mode k = 0 gets no Majorana mass from any orbit: its two
    neutral members keep the Dirac masses HALF_DAY (2 -+ sqrt2) of the neutrinos' table, whatever G. The modes +-1, +-2
    are conjugate and their masses come in pairs. So at large G (here 10^6), for every set of standing orbits, N steps
    by 2 below HALF_DAY (2 - sqrt2) (to 4 with one orbit, 8 with two or more), then by 1 at each k = 0 mass, to 10."""
    import itertools
    import math
    from physics.math import counts as C
    from physics.observer.particles import neutrino_table as N
    k0 = N.ring_mode_zero_masses()
    want = [C.HALF_DAY * (2 - math.sqrt(2)), C.HALF_DAY * (2 + math.sqrt(2))]
    assert len(k0) == 2 and all(abs(a - b) < 1e-9 for a, b in zip(k0, want))
    for r in range(1, len(N.Ms.ring_orbits()) + 1):
        for orbits in itertools.combinations(range(len(N.Ms.ring_orbits())), r):
            levels = N.seesaw_levels(1e6, orbits)
            below = [round(n, 6) for x, n in levels if x < want[0] * (1 - 1e-6)]
            assert all(n % 2 == 0 for n in below), (orbits, below)
            assert max(below) == (4 if r == 1 else 8), (orbits, below)
            at = {round(x, 6): round(n, 6) for x, n in levels}
            assert at[round(want[0], 6)] == max(below) + 1 and at[round(want[1], 6)] == 10, (orbits, at)
            assert round(levels[-1][1], 6) == 10


def _light_neutrinos_today() -> str:
    from physics.observer.particles import neutrino_table as N
    from physics.data import pdg as PM
    m = PM.value("S007NE")
    err = max(m.error_positive, m.error_negative)
    pull = lambda n: f"{(n - m.value) / err:+.1f}"
    four, ten = N.invisible_count(N.light_by_the_modem()), N.invisible_count(N.light_by_the_modem(None))
    return (f"the Z sees every neutral L root alike (g_Z = T3 = 1/2) and no ring root; under the modem's mass "
            f"m^2 = 4 E_e E_o every one is light (4 * 216 < m_Z^2 = 900 * 64/49), so the families count {four} "
            f"({pull(four)} errors from {m.value} +- {err}) and the ring {ten} ({pull(ten)}); the ring seesaw (G, unit put "
            f"in) gives 4 or 8 light in conjugate pairs plus the two ring-mode-0 members at 15(2 -+ sqrt2), so its plateaus "
            f"are 2, 4, (6, 8), then 5 or 9, 10 at large G: never 3; at finite G the count is not whole (G = 1, four "
            f"orbits: 3.02 between the masses 4.22 and 8.79), so a tuned G with a tuned unit would land on the target: "
            f"two put-ins, a fit (run 2701; CRY-1576, CRY-1695)")


@expected_failure(_light_neutrinos_today())
def test_target_the_number_of_light_neutrinos_is_the_pdgs() -> None:
    """Target (PDG, data.pdg S007NE: the number of light neutrino types from the Z's invisible width,
    2.9963 +- 0.0074): Gamma_inv/Gamma_nu, the sum of (g_Z/g_nu)^2 over the Z-coupled neutral members of the families
    whose mass lets a pair fit under the Z (PAIR m < m_Z), is the PDG's within its error. The mass law with no free
    number is the modem's projection (neutrino_table.light_by_the_modem)."""
    from physics.observer.particles import neutrino_table as N
    from physics.data import pdg as PM
    m = PM.value("S007NE")
    n_light = N.invisible_count(N.light_by_the_modem())
    assert abs(n_light - m.value) <= max(m.error_positive, m.error_negative), n_light


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    import sys
    sys.exit(main())


def test_CRY_NEW_73_a_free_line_climbs_the_stack_at_its_hypercharge_rate() -> None:
    """Target: the hypercharge Y of the Standard Model. Run 2286 (CRY-NEW-73): a line with no corners, followed on E9's
    stack for a day (feynman.histories_stack), ends one level per -6Y lower: e_L (Y = -1/2) drops 3 levels a day, and
    every root ends where its hypercharge puts it, with its whole amplitude on one level."""
    import numpy as np
    from physics.math import kind as P
    from physics.math.e8 import ROOTS
    from physics.machine.tick import DAY
    from physics.modem.screen import feynman as F
    none = np.zeros((len(ROOTS), len(ROOTS)), dtype=np.int64)
    span = 2 * DAY
    for r in ROOTS:
        amp = F.histories_stack(r, none, DAY, 0, span=span)[0]
        levels = np.nonzero(np.abs(amp).sum(axis=1))[0]
        assert len(levels) == 1, (r, levels)
        assert int(levels[0]) - span == -P.particle(r).drift, (P.particle(r).name, int(levels[0]) - span)
    e_l = [p for p in P.all_particles() if p.name == "L" and p.charge == -1][0]
    assert e_l.drift == 3


def test_every_left_electron_reaches_its_partners_conjugate_by_meetings() -> None:
    """The chains of meetings (modem.screen.chain): an electron's mass needs its left root e_L to become -e^c. Over the
    50 pairs (5 left electrons, 10 e^c) of the one label set, e_L reaches -e^c in one meeting when the two differ by a
    root (d^2 = 2: 30 pairs, one chain) and in two otherwise (d^2 = 4: 20 pairs, twelve chains). Each meeting weighs the
    share of the day on which both carry a bit: the best chains weigh 2/5 (one meeting) and 1/9 (two), while e_L and
    e^c themselves share a tenth of the day in every pair."""
    from collections import Counter
    from fractions import Fraction
    from physics.modem.screen import chain
    rows = chain.survey(3)
    assert Counter((r["d2"], r["L"], r["n_chains"], r["best_weight"]) for r in rows) == Counter(
        {(2, 1, 1, Fraction(2, 5)): 30, (4, 2, 12, Fraction(1, 9)): 20})
    assert {r["left_share_with_right"] for r in rows} == {Fraction(1, 10)}
