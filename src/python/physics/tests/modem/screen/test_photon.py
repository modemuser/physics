"""Is the W the photon? Light in the Cartan (run 2725).

The owner, 16 Dec: "could it be that what we called the W is just mislabeled, and it's the photon? A photon is 2 halves
meeting. And the W is the 2-tick loop. It makes stuff tick." The raster calls the roots +-u2 'light' (|sigma| = 2, the
fastest move); the labels name u2 the W. Run 2724 (tests/modem/screen/test_meetings.py) showed that no reversible meeting on
two roots that keeps their sum annihilates every electron pair: light is one of the 120 opposite pairs.

Here the chronon's state is extended by E8's zero weights, 248 = 240 roots + 8 Cartan directions: a state is a root,
or a zero weight Z(H) with a direction H in the Cartan (modem.screen.meetings.State). Two halves meeting, a + (-a) = 0, is a
zero weight; in E8's algebra [E_a, E_-a] = H_a, the Cartan direction along a.

The targets (established, rule 22), each with its source:
    1. Georgi and Glashow 1974 (PRL 32, 438): sin^2 theta_W = 3/8 at unification; here from the raster's own u2 and the
       charge vector q of the package's labels.
    2. The PDG (Review of Particle Physics 2024, ch. 10, Table 10.2): sin^2 theta_W(M_Z) in MS-bar, from the package's
       running.
    3. The photon is neutral and its own antiparticle (C = -1): a state 'a and -a met' is; a root never is.
    4. Dirac 1930 and Breit and Wheeler 1934: every electron-positron pair at rest annihilates into two lights, and two
       lights make the pair back; with the sum kept, CPT whole (Lueders 1954, Pauli 1955), built from W(E8) alone.
    5. The 511 keV line (para-positronium's two-photon decay): the two lights fly back to back at light's speed, each
       with one electron's energy.
    6. The photon couples to the electric charge (QED's vertex e Q; Feynman 1949): the light of a met pair has a photon
       part in proportion to its charge, none for a neutral pair.
    7. Quantum mechanics (Wigner 1931): a meeting is unitary on the amplitudes.
    8. The PDG: the W's mass (S043M).

Run:  PYTHONPATH=src/python python src/python/physics/tests/modem/screen/test_photon.py
"""
from __future__ import annotations

import sys
from fractions import Fraction as F

import numpy as np

from physics.math import e8, kind as particles
from physics.observer import dictionary
from physics.math.counts import DAY, RANK, ROOT_COUNT
from physics.data import pdg
from physics.modem.screen import meetings as M
from physics.modem.screen import raster as E
from physics.modem.translation import unification as U
from physics.tests.targets import expected_failure, run_module

U2 = tuple(int(v) for v in E.R[E.U2POS])


def _root(a: int) -> M.State:
    return M.root_state(a)


def _group() -> list[np.ndarray]:
    """Elements of W(E8) to test equivariance with: the nine reflections of the affine diagram's nodes, the tick w,
    c0 (the inverter), -c0 and C = -1."""
    out = [np.array(s, dtype=np.int64) for s in e8.S]
    out += [E._w, E.INVERTER, -E.INVERTER, -np.eye(RANK, dtype=np.int64)]
    return out


def _domain() -> list[tuple[M.State, M.State]]:
    """Every ordered opposite root pair, every ordered pair of zero weights (Z(h), Z(-h)) with h a root, and a sample of
    pairs the meeting leaves alone."""
    out = []
    for a in range(ROOT_COUNT):
        n = int(E.NEG[a])
        out.append((_root(a), _root(n)))
        out.append((M.zero_state(E.R[a]), M.zero_state(E.R[n])))
        out.append((_root(a), _root(int(E.REFL[a][(a * 7) % ROOT_COUNT]))))
        out.append((M.zero_state(E.R[a]), M.zero_state(E.R[(a * 11) % ROOT_COUNT])))
        out.append((_root(a), M.zero_state(E.R[n])))
    return out


# ------------------------------------------------------------------------------------------------ the targets

def test_target_sin2_theta_w_is_three_eighths_at_unification_from_the_raster() -> None:
    """Georgi and Glashow 1974: sin^2 theta_W = 3/8 at unification. On the raster: q, the charge vector of the package's
    labels (Q(a) = <a, q> on all 240 roots), and u2, the W's root, meet at cos^2(u2, q) = 3/8; q = u2/2 + Y with
    u2/2 = P_2 q the charge's period-2 clock (the weak isospin T3) and Y orthogonal to u2 (the hypercharge). With
    A = sin theta_W W3 + cos theta_W B, cos^2(u2, q) is sin^2 theta_W."""
    q = M.charge_vector()
    assert M.form(U2, q) ** 2 / (M.form(U2, U2) * M.form(q, q)) == F(3, 8)
    t3 = M.clock_part_of_vector(2, q)
    assert t3 == tuple(F(x, 2) for x in U2)
    y = tuple(a - b for a, b in zip(q, t3))
    assert M.form(y, U2) == 0
    assert (M.form(t3, t3), M.form(y, y), M.form(q, q)) == (F(1, 2), F(5, 6), F(4, 3))
    assert M.form(t3, t3) / M.form(q, q) == F(3, 8)


@expected_failure("the package's one-loop running (modem.translation.unification.weak_angle_from_three_meeting: the three couplings "
                  "meet, from the hinge's alpha_em = 1/128 and alpha_s = 1/10) reaches sin^2 theta_W(M_Z) = 2753/12864 "
                  "= 0.2140, against the PDG's MS-bar 0.2313: 0.017 off, hundreds of the PDG's errors")
def test_target_sin2_theta_w_at_the_z_from_the_package_running() -> None:
    """The PDG (2024, Table 10.2; physics.data.pdg row sin2_theta_w_msbar_mz): sin^2 theta_W(M_Z) in MS-bar, reached by
    running down from unification (where it is 3/8) with the package's own one-loop slopes."""
    meas = pdg.review("sin2_theta_w_msbar_mz")
    _, s2 = U.weak_angle_from_three_meeting()
    assert abs(float(s2) - meas.value) <= 3 * meas.error_positive


def test_target_the_photon_is_neutral_and_its_own_antiparticle_and_no_root_is() -> None:
    """The photon is neutral and its own antiparticle, C = -1. A zero weight 'a and -a met', Z(H_a), has charge 0 and
    C Z(H) = Z(-H), minus itself; a root never: C a = -a is another root, so every neutral root has a distinct partner
    (the photon is not a root, and +-u2, charge +-1, are the W+ and W-)."""
    for a in range(ROOT_COUNT):
        z = M.zero_state(E.R[a])
        assert M.state_charge(z) == 0
        assert M.conjugate_state(z) == M.zero_state(-E.R[a])
        r = _root(a)
        assert M.conjugate_state(r) != r and M.conjugate_state(r) == _root(int(E.NEG[a]))
    neutral = [a for a in range(ROOT_COUNT) if M.state_charge(_root(a)) == 0]
    assert all(int(E.NEG[a]) != a for a in neutral)
    assert (M.state_charge(_root(E.U2POS)), M.state_charge(_root(E.U2NEG))) == (1, -1)


def test_target_every_electron_pair_annihilates_into_two_zero_weight_lights_and_back() -> None:
    """Dirac 1930 and Breit and Wheeler 1934, with the sum kept, run back, CPT whole and built from W(E8) alone: the
    meeting K (modem.screen.meetings.cartan_meeting) sends (a, -a) to (Z(H_a), Z(-H_a)) and back, for every root a, so for
    each of the five electron roots at every phase; it commutes with the nine reflections, the tick, c0 and C, so it
    is built from W(E8), the same at every phase, and kept by Theta (c0 acting on the Cartan as on the roots): an
    involution kept by Theta, CPT whole (run 2719)."""
    for s1, s2 in _domain():
        t1, t2 = M.cartan_meeting(s1, s2)
        assert M.weight_sum(t1, t2) == M.weight_sum(s1, s2)
        assert (np.array(t1.v) + np.array(t2.v) == np.array(s1.v) + np.array(s2.v)).all()
        assert M.cartan_meeting(t1, t2) == (s1, s2)
        for g in _group():
            assert M.cartan_meeting(M.act(g, s1), M.act(g, s2)) == (M.act(g, t1), M.act(g, t2))
    for e in M.electron_roots():
        for t in range(DAY):
            a = int(E.TICK_POW[t][e])
            out = M.cartan_meeting(_root(a), _root(int(E.NEG[a])))
            assert all(s.kind == 'zero' for s in out)
            assert M.cartan_meeting(*out) == (_root(a), _root(int(E.NEG[a])))


@expected_failure("the zero weights Z(+-H_e) keep the electron's vector, so they hop (linearly, as raster.FullHop's "
                  "lattice states) as the electron and positron would: sigma = <H_e, u2> = 0, at rest, not at light's "
                  "speed; and a zero weight at light's speed (|<H, u2>| = 2) has |P_2 H|^2 >= 2, so energy >= 30 against "
                  "the electron's 6: no light at light's speed carries one electron's energy")
def test_target_the_two_lights_fly_back_to_back_at_light_speed_each_with_one_electron_energy() -> None:
    """The 511 keV line (para-positronium at rest, two photons): the two lights of a pair at rest move at light's speed
    (|sigma| = 2, the raster's fastest), back to back in space, and each carries the energy of one electron at rest
    (the package's energy, reflect.sides: the clocks weighted by their turns a day)."""
    for e in M.electron_roots():
        z1, z2 = M.cartan_meeting(_root(e), _root(int(E.NEG[e])))
        for z in (z1, z2):
            assert abs(M.form(z.v, U2)) == 2
            assert M.vector_energy(z.v, M.TURNS) == M.energy(e, M.TURNS)
        sp = M.vector_move(z1.v, 0) - M.vector_move(z1.v, 0).mean()
        assert sp.any()


def test_target_the_light_of_a_met_pair_couples_to_its_charge() -> None:
    """The photon couples to the electric charge (QED's vertex e Q, Feynman 1949): the photon part of the light a met
    pair makes, the part of H_a along q, is <a, q>/|q|^2 = (3/4) Q(a); a neutral pair (a neutrino with its
    antineutrino) makes no photon part, so it does not annihilate into light."""
    q = M.charge_vector()
    for a in range(ROOT_COUNT):
        z, _ = M.cartan_meeting(_root(a), _root(int(E.NEG[a])))
        assert M.photon_part(z.v) == F(3, 4) * M.state_charge(_root(a))
        if M.state_charge(_root(a)) == 0:
            assert M.form(z.v, q) == 0


@expected_failure("as a linear map on the amplitudes the meeting sends E_a (x) E_-a to H_a (x) (-H_a); the 240 tensors "
                  "a (x) a span only Sym^2 of the 8-dimensional Cartan, 36 dimensions: 240 opposite ordered pairs "
                  "cannot run back linearly; the meeting is a bijection of lattice-vector states, not a unitary map")
def test_target_the_meeting_is_unitary_on_the_amplitudes() -> None:
    """Quantum mechanics (Wigner 1931): a meeting is unitary, so as a linear map on the amplitudes of the 248 (x) 248 it
    is injective on the 240 ordered opposite pairs E_a (x) E_-a it acts on."""
    assert M.amplitude_rank() == ROOT_COUNT


@expected_failure("the raster's +-u2 move at light's speed (|sigma| = 2, the fastest move), massless as the unbroken W "
                  "above the electroweak scale; nothing on the raster breaks the symmetry, so nothing gives the W a mass")
def test_target_the_w_has_its_measured_mass() -> None:
    """The PDG (S043M, the W's mass): the W is massive, so the raster's +-u2 (the W+ and W-) move slower than light, and
    their mass in the package's units is the PDG's."""
    m_w = pdg.mass("S043")
    assert abs(int(E.SIGMA[E.U2POS])) < 2
    assert m_w.error_positive is not None
    assert abs(M.w_mass() - m_w.value) <= m_w.error_positive  # type: ignore[attr-defined]


# ------------------------------------------------------------------------------------------------ guards (rule 21)

def test_plus_minus_u2_are_the_w_with_charge_plus_minus_one() -> None:
    """The labels name +-u2 the W (dictionary.root_label; the raster carries no names since run 2731, until then it renamed
    them 'light'), and the raster gives them charge +-1 (raster.CHARGE): +-u2 are the W+ and W-, the raster's fastest
    movers."""
    assert (E.CHARGE[E.U2POS], E.CHARGE[E.U2NEG]) == (1.0, -1.0)
    assert dictionary.root_label(E.U2POS) == dictionary.root_label(E.U2NEG) == 'W'
    assert dictionary.name(particles.particle(e8.ROOTS[E.U2POS])) == 'W' == dictionary.name(particles.particle(e8.ROOTS[E.U2NEG]))
    assert (int(E.SIGMA[E.U2POS]), int(E.SIGMA[E.U2NEG])) == (2, -2)


def test_u2_is_the_period_two_clock() -> None:
    """Parseval (CRY-1650): u2 lies wholly in the period-2 clock, and the period-2 clock is the line of u2 (dimension 1):
    the W is the 2-tick loop, w u2 = -u2."""
    assert M.clock_parts(E.U2POS) == {1: 0, 2: 2, 3: 0, 5: 0}
    assert M.clock_dimensions()[2] == 1
    assert M.clock_part_of_vector(2, U2) == tuple(F(x) for x in U2)
    assert int(E.TICK_PERM[E.U2POS]) == E.U2NEG


def test_the_charge_is_linear_in_the_root() -> None:
    """One vector q with Q(a) = <a, q> on all 240 roots, exactly (the package's labels; raster.CHARGE agrees): |q|^2 = 4/3,
    <u2, q> = 1. Its clocks (computed, run 2725): the period-2 part is u2/2 (T3), the rest is the steady clock alone,
    Y = P_1 q, |Y|^2 = 5/6 (the hypercharge is the day sum's direction); the clocks 3 and 5 carry no charge. So the
    electroweak plane span(T3, Y) is the tick's two real eigenlines, w = -1 on T3 and w = +1 on Y, and the tick turns
    Q = Y + T3 into Y - T3 (the W+ into the W-)."""
    q = M.charge_vector()
    for a in range(ROOT_COUNT):
        assert M.form(tuple(int(v) for v in E.R[a]), q) == particles.particle(e8.ROOTS[a]).charge
        assert float(M.state_charge(_root(a))) == E.CHARGE[a]
    assert (M.form(q, q), M.form(U2, q)) == (F(4, 3), 1)
    parts = {d: M.form(M.clock_part_of_vector(d, q), M.clock_part_of_vector(d, q)) for d in M.CLOCKS}
    assert sum(parts.values()) == F(4, 3)
    assert parts == {1: F(5, 6), 2: F(1, 2), 3: 0, 5: 0}
    y = M.clock_part_of_vector(1, q)
    assert tuple(a - b for a, b in zip(q, M.clock_part_of_vector(2, q))) == y
    wq = tuple(sum(int(E._w[i, j]) * q[j] for j in range(RANK)) for i in range(RANK))
    assert wq == tuple(a - b for a, b in zip(y, M.clock_part_of_vector(2, q)))


def test_the_running_starts_from_the_raster_angle() -> None:
    """At alpha_1 = alpha_2 the running's sin^2 theta_W is k/(1 + k), k = sum T3^2 / sum Y^2 over the 240 roots
    (modem.translation.unification): 3/8, the raster's cos^2(u2, q)."""
    k = U.hypercharge_normalisation()
    q = M.charge_vector()
    assert k / (1 + k) == F(3, 8) == M.form(U2, q) ** 2 / (M.form(U2, U2) * M.form(q, q))


def test_the_meeting_is_unique_up_to_exchanging_the_two_lights() -> None:
    """A meeting that commutes with W(E8) gives (a, -a) a direction H(a) fixed by the stabiliser of a, which is generated
    by the mirrors orthogonal to a (126 roots spanning a-perp, 7 dimensions): its fixed space is the line of a, so
    H(a) = lambda a; keeping the energy (quadratic) forces lambda = +-1, and -1 is +1 with the two lights exchanged."""
    for a in range(ROOT_COUNT):
        assert M.stabiliser_fixed_dimension(a) == 1
    e = M.electron_roots()[0]
    for lam in (1, -1, 2, 3):
        kept = M.vector_energy(lam * E.R[e], M.TURNS) == M.energy(e, M.TURNS)
        assert kept == (lam * lam == 1)


def test_the_energy_is_kept_and_light_speed_costs_thirty() -> None:
    """The meeting keeps each chronon's vector, so the energy (sum_d turns_d |P_d v|^2): E(Z(H_a)) = E(a) for every a, 6
    and 6 for an electron pair. A zero weight's energy is at least 15 <H, u2>^2 / 2 (the period-2 clock alone), so at
    light's speed (|<H, u2>| = 2) at least 30: checked on all roots and all sums of two roots."""
    for a in range(ROOT_COUNT):
        assert M.vector_energy(E.R[a], M.TURNS) == M.energy(a, M.TURNS)
    for e in M.electron_roots():
        assert M.energy(e, M.TURNS) == 6
    vs = {tuple(int(x) for x in E.R[a] + E.R[b]) for a in range(ROOT_COUNT) for b in range(ROOT_COUNT)}
    for v in vs:
        s = M.form(v, U2)
        assert M.vector_energy(np.array(v), M.TURNS) >= F(15, 2) * s * s
    assert min(M.vector_energy(np.array(v), M.TURNS) for v in vs if abs(M.form(v, U2)) == 2) == 30


def test_the_lights_of_a_resting_pair_move_as_the_pair() -> None:
    """Read linearly (raster.FullHop's hop on lattice vectors), a zero weight hops as its vector: the lights of an electron
    pair move as the electron and the positron would, opposite (the total move 0 kept) and only in time (sigma 0)."""
    for e in M.electron_roots():
        z1, z2 = M.cartan_meeting(_root(e), _root(int(E.NEG[e])))
        for p in range(4):
            assert (M.vector_move(z1.v, p) == M.move(e, p)).all()
            assert (M.vector_move(z2.v, p) == -M.move(e, p)).all()
        sp = M.vector_move(z1.v, 0) - M.vector_move(z1.v, 0).mean()
        assert not sp.any()
    for a in range(ROOT_COUNT):
        assert (M.vector_move(E.R[a], 1) == M.move(a, 1)).all()


def test_the_electron_light_is_hypercharge_only() -> None:
    """A resting electron has sigma 0, so H_e has no period-2 (W3) part: its electroweak part is along Y alone,
    <H_e, Y>/|Y|^2 Y = -(6/5) Y, its steady clock (|P_1 e|^2 = 6/5); of that part the share along the photon's direction q is |Y|^2/|q|^2 = 5/8, the rest
    (3/8) along the Z."""
    q = M.charge_vector()
    t3 = M.clock_part_of_vector(2, q)
    y = tuple(a - b for a, b in zip(q, t3))
    for e in M.electron_roots():
        h = tuple(int(v) for v in E.R[e])
        assert M.form(h, U2) == 0
        assert M.form(h, y) / M.form(y, y) == F(-6, 5)
    assert M.form(y, y) / M.form(q, q) == F(5, 8)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
