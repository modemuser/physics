"""The neutral partner of the pi+, asked of the machine (run 2797; physics.observer.particles.neutral_partner).

The dictionary labels the pi0 (u, ubar) and the omega the same; the PDG's pi0 is (u ubar - d dbar)/sqrt 2, its omega
(u ubar + d dbar)/sqrt 2, and the numbering scheme's 111 reads d dbar. Which is it is not put to a person: the step of
a root acts on a pair of root vectors through E8's bracket (math.e8.bracket), and the pi+'s own step gives its neutral
partner. First the published targets, then what the machine gives, then which of the package's rules can tell the two
combinations apart, then the tick. A target the package does not reach is an expected failure stating it."""
from __future__ import annotations

import sys
from fractions import Fraction as F

import numpy as np

from physics.data import pdg, pdg_mc
from physics.math import e8
from physics.math.counts import DAY, ROOT_COUNT
from physics.math.e8 import bracket as B
from physics.observer import dictionary as D
from physics.observer.particles import composites as C
from physics.observer.particles import hadrons as H
from physics.observer.particles import neutral_partner as N
from physics.tests.targets import expected_failure, run_module

PLACES = range(5)                                  # the ring's five places
COLOURS = range(3)
REPRESENTATIVES = 24                               # cocycle representatives drawn (of 2^28), seeded


def _pdg_state(name: str, charge: int) -> pdg_mc.State:
    return next(s for s in pdg_mc.states() if s.name == name and s.charge == charge)


def _first_generation() -> tuple[e8.Root, e8.Root]:
    """the dictionary's pi+ of one colour: (u, d), its roots being u and -d"""
    u, dbar = D.roots(D.HADRON["pi+"])
    return e8.Root(u), -e8.Root(dbar)


# ------------------------------------------------------------------------------------------------ the targets

def test_target_the_pion_has_three_charge_states_and_the_omega_one() -> None:
    """Target (PDG, data.pdg_mc): the pion is listed in the charge states +1 (211) and 0 (111), with the antiparticle of
    211 at -1; the omega(782) at 0 only. Here: the steps of the pi+'s own lowering root run through exactly three
    states of charges +1, 0, -1 and stop; the combination orthogonal to the middle one is a multiplet of one state of
    charge 0."""
    pion = sorted({s.charge for s in pdg_mc.states() if s.name == "pi"} | {-_pdg_state("pi", 1).charge})
    omega = sorted({s.charge for s in pdg_mc.states() if s.name == "omega(782)"})
    u, d = _first_generation()
    assert sorted(N.charge(s) for s in N.multiplet(N.charged(u, d), d - u)) == pion == [-1, 0, 1]
    assert [N.charge(s) for s in N.multiplet(N.singlet(u, d), d - u)] == omega == [0]


def test_target_the_neutral_partners_two_photon_count_is_one() -> None:
    """Target (Adler 1969, Phys. Rev. 177, 2426; Bell and Jackiw 1969, Nuovo Cim. A 60, 47; the measured pi0 -> 2 gamma
    width needs N_c = 3): the count N_c sum 2 T3 Q^2 = 1 (hadrons.pi0_count, green since run 2319). Here the weights
    2 T3 = +1 on u, -1 on d are not typed: they are the machine's combination, sum over the colours of
    coefficient x Q^2 on the neutral partner = 3 (4/9 - 1/9) = 1. On the other combination the same sum is 5/3."""
    assert N.two_photon_count(N.neutral_partner) == H.pi0_count() == 1
    assert N.two_photon_count(N.singlet) == F(5, 3)


def test_target_the_schemes_quarks_of_the_neutral_mesons_are_in_the_machines_combination() -> None:
    """Target (the PDG's Monte Carlo numbering scheme, data.pdg_mc.quarks): the digits of the pi0's 111 read d dbar, the
    omega's 223 u ubar; the scheme writes one flavour pair for a meson that is a mixture. Here: the machine's neutral
    partner and its singlet each hold both pairs, u ubar and d dbar, with coefficients of one size, so the scheme's
    pair of each is in each (and so is the dictionary's u ubar)."""
    code = {v: k for k, v in D.QUARK_CODE.items()}
    u, d = _first_generation()
    for mcid, state in ((D.HADRON["pi0"].mcid, N.neutral_partner(u, d)), (D.HADRON["omega"].mcid, N.singlet(u, d))):
        q, qbar = sorted(pdg_mc.quarks(mcid), reverse=True)
        read = N.read(state)
        assert set(read) == {("u", "ubar"), ("d", "dbar")}
        assert (code[q], code[-qbar] + "bar") in read and tuple(D.HADRON["pi0"].quarks) in read
        assert len({abs(c) for c in read.values()}) == 1


@expected_failure(lambda: "the dictionary's pi0 and omega are one label, " + repr(D.HADRON["pi0"].quarks) + ": one pair "
                  "of roots each, where the machine's neutral partner of the dictionary's own pi+ is two pairs, "
                  + repr(N.read(N.neutral_partner(*_first_generation()))) + ", and the combination its step kills is "
                  + repr(N.read(N.singlet(*_first_generation()))))
def test_target_the_dictionarys_pi0_is_the_neutral_partner_of_its_pi_plus() -> None:
    """Target (PDG: pi+, pi0, pi- are one multiplet, I = 1; the omega is I = 0, a different particle of mass
    data.pdg M001 against S009): the dictionary's pi0, read as pairs of quark entries, is the machine's neutral
    partner of the dictionary's pi+, and its omega is not its pi0."""
    u, d = _first_generation()
    assert pdg.mass(C.HADRONS["omega"][2]).value != pdg.mass(C.HADRONS["pi0"][2]).value
    assert D.HADRON["pi0"].quarks != D.HADRON["omega"].quarks
    assert {tuple(D.HADRON["pi0"].quarks)} == set(N.read(N.neutral_partner(u, d)))


def _masses_today() -> str:
    rows = N.rule_table()
    return ("every rule of composites is a number on a set of roots: on the two pairs the whole rule gives "
            f"{rows[('whole', 'left')]} (the summed vector is nought), the parts rules "
            + ", ".join(f"{k[1]} {v}" for k, v in rows.items() if k[0] == "parts")
            + f"; a number on each pair has one mean on u ubar - d dbar and on u ubar + d dbar, so m_omega/m_pi0 = 1 "
            f"or 0/0 against {pdg.mass(C.HADRONS['omega'][2]).value / pdg.mass(C.HADRONS['pi0'][2]).value:.3f}")


@expected_failure(_masses_today)
def test_target_the_pi0_and_the_omega_have_their_measured_masses() -> None:
    """Target (PDG, data.pdg: pi0 S009, omega(782) M001; 134.98 and 782.66 MeV): under one composition of the package
    the mass on the machine's u ubar + d dbar over the mass on its u ubar - d dbar is the measured m_omega/m_pi0
    within composites' 5 per cent."""
    measured = pdg.mass(C.HADRONS["omega"][2]).value / pdg.mass(C.HADRONS["pi0"][2]).value
    ratios = [N.mass_ratio_on_combinations(rule, content) for rule, content in C.COMPOSITIONS]
    assert any(r is not None and abs(r / measured - 1) <= C.MATCH_TOL for r in ratios), ratios


# ------------------------------------------------------------------------------------------------ what the machine gives

def test_the_step_of_the_pi_plus_gives_u_ubar_minus_d_dbar() -> None:
    """T_- = ad E_w (x) 1 + 1 (x) ad E_w with w = d - u (a W root), on the pi+ = E_u (x) E_(-d):
        T_- (E_u (x) E_(-d)) = eps(w, u) E_d (x) E_(-d) + eps(w, -d) E_u (x) E_(-u),   eps(w, u) eps(w, -d) = -1,
    for the dictionary's own pi+ and for every colour at every ring place (15 doublets): u ubar - d dbar up to one
    overall sign. The same on the lepton doublets (nu, e) of every place pair."""
    u, d = _first_generation()
    assert D.name(d - u) == "W"
    got = N.read(N.neutral_partner(u, d))
    assert got[("u", "ubar")] == -got[("d", "dbar")] and abs(got[("u", "ubar")]) == 1
    seen = 0
    for k in PLACES:
        for c in COLOURS:
            u, d = N.quark_doublet(c, k)
            s = N.neutral_partner(u, d)
            assert set(s) == {(u, -u), (d, -d)} and s[(u, -u)] * s[(d, -d)] == -1
            assert N.relative_sign(u, d) == -1
            seen += 1
    assert seen == 15
    leptons = N.lepton_doublets()
    assert len(leptons) == 10 and all(N.relative_sign(nu, e) == -1 for nu, e in leptons)


def test_the_sign_is_no_convention() -> None:
    """The cocycle's representative is free in 28 bits (bracket.cocycle_free_bits). Over 24 drawn representatives the
    single signs eps(w, u) and eps(w, -d) both occur as +1 and as -1, and their product is -1 every time, on all 15
    quark doublets: eps(w, u) eps(w, -d) = eps(w, u)^2 eps(w, w) = (-1)^(|w|^2/2). And the pair states themselves do
    not move: the coboundary between two representatives is even, f(-a) = f(a), so E_a (x) E_(-a) -> f(a)^2 = 1 times
    itself; (E_a|E_(-a)) = -1 in every representative."""
    rng = np.random.default_rng(2797)
    singles = set()
    base = B.cocycle_matrix()
    for _ in range(REPRESENTATIVES):
        bm = B.random_cocycle_matrix(rng)
        assert B.cocycle_conditions_hold(bm)
        f = B.coboundary(base, bm)
        assert all(f[i] == f[e8.INDEX[-e8.Root(r)]] for i, r in enumerate(e8.ROOTS))
        for k in PLACES:
            for c in COLOURS:
                u, d = N.quark_doublet(c, k)
                s = N.neutral_partner(u, d, bm)
                singles.add((s[(d, -d)], s[(u, -u)]))
                assert N.relative_sign(u, d, bm) == -1
    assert singles == {(1, -1), (-1, 1)}
    assert B.cocycle_free_bits() == 28


def test_every_roots_step_does_the_same() -> None:
    """Nothing in the sign is the weak step's own: for every root w and every root a with <a, w> = -1 (13440 ordered
    pairs, 240 x 56), the step of w on E_a (x) E_(-(a + w)) gives E_(a+w) (x) E_(-(a+w)) and E_a (x) E_(-a) with
    opposite signs."""
    assert N.step_signs() == {-1: ROOT_COUNT * 56}


def test_the_other_combination_is_killed_by_the_step_and_its_opposite() -> None:
    """u ubar + d dbar is killed by T_- (w = d - u) and by T_+ (-w): a multiplet of one. The neutral partner is not:
    T_- of it is -+2 E_d (x) E_(-u) (the pi-), a third step gives nought, and T_+ takes it back to +-2 pi+. Three states
    and one: 2 x 2 = 3 + 1, on every colour and place."""
    for k in PLACES:
        for c in COLOURS:
            u, d = N.quark_doublet(c, k)
            w = d - u
            one = N.singlet(u, d)
            assert N.step(w, one) == {} and N.step(-w, one) == {}
            pi0 = N.neutral_partner(u, d)
            down = N.step(w, pi0)
            assert set(down) == {(d, -u)} and abs(down[(d, -u)]) == 2 and N.step(w, down) == {}
            up = N.step(-w, pi0)
            assert set(up) == {(u, -d)} and abs(up[(u, -d)]) == 2
            assert len(N.multiplet(N.charged(u, d), w)) == 3 and len(N.multiplet(one, w)) == 1


def test_the_colourless_pair_is_the_plain_sum_over_the_colours() -> None:
    """The sum over the three colours of E_q (x) E_(-q), all signs +1, is killed by the step of every gluon root (six),
    for u and for d at every place: the colourless u ubar is the plain sum, and so are the colourless neutral partner
    sum_c (u ubar - d dbar)_c and its singlet."""
    gluons = [e8.Root(p.root) for p in D.of("gluon")]
    assert len(gluons) == 6
    for k in PLACES:
        for t in (0, 1):
            state = {(q, -q): 1 for q in (N.quark_doublet(c, k)[t] for c in COLOURS)}
            assert all(N.step(g, state) == {} for g in gluons)


def test_the_right_handed_u_and_d_are_joined_by_a_root_of_the_kind_e() -> None:
    """The dictionary's right-handed u and d (fermion_roots, hand -1) of each generation: of the nine pairs of roots,
    three differ by a root (the pairs of one colour, <u, d> = 1), and that root is one and the same for the three
    colours, of the kind e (charge -1, no weak isospin), not a W root. Its step gives the same sign: u ubar - d dbar on
    the right-handed pairs too. So the machine has two steps between u and d, the W root on the left-handed roots and
    an e root on the right-handed; the textbook's isospin turns both hands with one step."""
    for up, down in (("u", "d"), ("c", "s"), ("t", "b")):
        joined = [(e8.Root(a), e8.Root(b)) for a in D.fermion_roots(up, -1) for b in D.fermion_roots(down, -1)
                  if e8.Root(b) - e8.Root(a) in e8.INDEX]
        assert len(joined) == len(COLOURS)
        steps = {b - a for a, b in joined}
        assert len(steps) == 1 and {D.name(w) for w in steps} == {"e"}
        assert {D.reading(w).charge for w in steps} == {-1} and {D.reading(w).weak_isospin for w in steps} == {0}
        assert all(N.relative_sign(a, b) == -1 for a, b in joined)
        assert all(N.step(w, N.singlet(a, b)) == {} for a, b in joined for w in steps)


# ------------------------------------------------------------------------------------------------ which rules tell them apart

def test_the_rules_on_the_summed_vector_see_nought_for_both_pairs() -> None:
    """u + (-u) = d + (-d) = the zero vector. The whole rule (composites: the sides of the summed vector) gives (0, 0)
    and mass 0 for u ubar and for d dbar; the joined day g(a) + g(b) = g(a + b) (linear in the root) is the zero day
    for both. A rule that reads the sum cannot tell the pairs apart, nor any combination of them."""
    rows = N.rule_table()
    assert rows[("whole", "left")] == ((0, 0), (0, 0))
    for c in COLOURS:
        u, d = N.quark_doublet(c, 0)
        assert C.vsum((u, -u)) == C.vsum((d, -d)) == (0,) * len(u)
        assert C.sides(C.vsum((u, -u))) == C.sides(C.vsum((d, -d))) == (0, 0)


def test_the_rules_on_the_single_roots_are_numbers_on_each_pair() -> None:
    """The parts rules add a number of each root. u and d have their sides exchanged ((E_e, E_o) of d = (E_o, E_e) of u:
    the momentum D changes sign with T3, the mass 4 E_e E_o does not), and the right-handed parts added in 'right' and
    'dirac' give the two pairs different numbers ((12, 12) against (14, 14) for the right-handed). A number on each pair is a
    diagonal rule: its mean on x + y and on x - y is the one mean (r(x) + r(y))/2, so no parts rule tells u ubar -
    d dbar from u ubar + d dbar. The carriers' brightness |P_d a|^2 is the same for u and d on every carrier."""
    rows = N.rule_table()
    uu, dd = rows[("parts", "left")]
    assert uu == dd[::-1] and C.mass_squared(uu) == C.mass_squared(dd)
    for rule, content in C.COMPOSITIONS:
        assert N.mean_on_combination(rule, content, +1) == N.mean_on_combination(rule, content, -1)
    from physics.modem import modulation
    for c in COLOURS:
        u, d = N.quark_doublet(c, 0)
        assert modulation.brightness(u) == modulation.brightness(d)


def test_the_brackets_meeting_tells_the_two_combinations_apart() -> None:
    """The one rule of the package that is not a number on each pair is the bracket's two-body meeting Omega (the split
    Casimir, bracket.meeting_matrix_times_two_hv): 2 h^v Omega E_a (x) E_(-a) = -2 E_a (x) E_(-a) - sum over the 56
    roots b with <a, b> = 1 of E_b (x) E_(-b) + a Cartan part. On the colourless pairs of one ring place, in the
    Killing normalisation (h^v = 30):
        <Omega> = -3/60 = -1/20 on u ubar - d dbar,     -5/60 = -1/12 on u ubar + d dbar,     -4/60 on u ubar alone.
    Neither is an eigenvector. Their shares in Omega's five parts (1, 248, 3875, 27000, 30380 of g (x) g, eigenvalues
    -1, -1/2, -1/5, 1/30, 0): the neutral partner 0, 1/20, 5/28, 9/28, 9/20; the other combination 6/248 = 3/124,
    1/12, 1/7, 289/868, 5/12. The neutral partner has no share in E8's invariant, the other combination has. The same
    at every ring place."""
    om = B.meeting_matrix_times_two_hv()
    for a in (0, 17, 100):
        col = om[:ROOT_COUNT, a]
        assert col[a] == -2 and sorted(set(col.tolist())) == [-2, -1, 0]
        assert {e8.inner(e8.ROOTS[a], e8.ROOTS[b]) for b in np.nonzero(col == -1)[0]} == {1}
        assert int((col == -1).sum()) == 56
    for k in PLACES:
        pi0, omega, uu = N.neutral_vector(k), N.singlet_vector(k), N.colourless_vector(0, k)
        assert N.meeting_mean(pi0) == F(-1, 20) and N.meeting_mean(omega) == F(-1, 12)
        assert N.meeting_mean(uu) == F(-1, 15)
    shares_pi0, shares_omega = N.meeting_shares(N.neutral_vector(0)), N.meeting_shares(N.singlet_vector(0))
    assert sum(shares_pi0.values()) == sum(shares_omega.values()) == 1
    assert shares_pi0[F(-1)] == 0 and shares_omega[F(-1)] == F(6, 248)
    assert sum(lam * s for lam, s in shares_pi0.items()) == F(-1, 20)
    assert sum(lam * s for lam, s in shares_omega.items()) == F(-1, 12)
    assert shares_pi0 == {F(-1): 0, F(-1, 2): F(1, 20), F(-1, 5): F(5, 28), F(1, 30): F(9, 28), F(0): F(9, 20)}
    assert shares_omega == {F(-1): F(3, 124), F(-1, 2): F(1, 12), F(-1, 5): F(1, 7), F(1, 30): F(289, 868), F(0): F(5, 12)}


# ------------------------------------------------------------------------------------------------ the tick

def test_the_tick_takes_u_ubar_to_d_dbar_at_the_next_place() -> None:
    """The tick lifted to the algebra (bracket.tick_lift, an automorphism) sends E_a (x) E_(-a) to
    eta(a) eta(-a) E_(wa) (x) E_(-wa) with eta(a) eta(-a) = +1 on all 240 roots (it keeps (E_a|E_(-a)) = -1). On a
    quark root it turns the clock of two (T3 -> -T3), the clock of three (the colour) and the ring of five (place k
    -> k + 1): the colourless u ubar at place k goes to the colourless d dbar at place k + 1, d dbar to u ubar. So the
    dictionary's label (u, ubar) is not kept by the tick, even up to the place; one pair of one colour returns after
    30 ticks, a colourless pair after 10."""
    T = N.tick_on_pairs()
    perm, sign = T
    assert (sign == 1).all() and sorted(perm.tolist()) == list(range(ROOT_COUNT))
    for k in PLACES:
        nxt = (k + 1) % len(PLACES)
        assert (N.tick_image(N.colourless_vector(0, k), T) == N.colourless_vector(1, nxt)).all()
        assert (N.tick_image(N.colourless_vector(1, k), T) == N.colourless_vector(0, nxt)).all()
        assert N.tick_period(N.colourless_vector(0, k), T) == 10
    u, _ = N.quark_doublet(0, 0)
    one = np.zeros(ROOT_COUNT, dtype=np.int64)
    one[e8.INDEX[u]] = 1
    assert N.tick_period(one, T) == DAY


def test_the_tick_keeps_the_two_combinations_apart() -> None:
    """The tick never mixes the two combinations: the neutral partner at place k goes to MINUS the neutral partner at
    place k + 1, the singlet at k to the singlet at k + 1:
        w (u ubar - d dbar)_k = -(u ubar - d dbar)_(k+1),     w (u ubar + d dbar)_k = +(u ubar + d dbar)_(k+1).
    The singlet returns after 5 ticks, the neutral partner after 10 (after 5 it is minus itself). Summed round the
    ring the neutral partner is the tick's eigenvector of eigenvalue -1 (period 2: the odd mode of the clock of two),
    the singlet of eigenvalue +1 (steady). The meeting commutes with the tick: the means -1/20 and -1/12 ride along."""
    n = len(PLACES)
    T = N.tick_on_pairs()
    for k in PLACES:
        nxt = (k + 1) % n
        assert (N.tick_image(N.neutral_vector(k), T) == -N.neutral_vector(nxt)).all()
        assert (N.tick_image(N.singlet_vector(k), T) == N.singlet_vector(nxt)).all()
        assert N.tick_period(N.singlet_vector(k), T) == 5 and N.tick_period(N.neutral_vector(k), T) == 10
        assert (N.tick_image(N.neutral_vector(k), T, 5) == -N.neutral_vector(k)).all()
        assert N.meeting_mean(N.tick_image(N.neutral_vector(k), T)) == F(-1, 20)
        assert N.meeting_mean(N.tick_image(N.singlet_vector(k), T)) == F(-1, 12)
    ring_pi0 = sum(N.neutral_vector(k) for k in PLACES)
    ring_omega = sum(N.singlet_vector(k) for k in PLACES)
    assert (N.tick_image(ring_pi0, T) == -ring_pi0).all() and N.tick_period(ring_pi0, T) == 2
    assert (N.tick_image(ring_omega, T) == ring_omega).all() and N.tick_period(ring_omega, T) == 1


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
