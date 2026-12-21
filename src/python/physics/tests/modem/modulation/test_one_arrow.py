"""One arrow: the beginning and the wall (run 2721).

The targets (established, rule 22):
    Boltzmann 1877, 1896; Penrose 1979 (the past hypothesis): with reversible rules a coarse-grained entropy grows away
        from a low-entropy start in both directions of time; the arrow comes from the start, not from the rules.
    Loschmidt 1876: reversing a grown state runs it back down to the start; the rules allow the fall.
    Hawking 1971 (the area theorem) and Bekenstein 1974 (the generalised second law): a horizon's record never
        decreases; its area plus the entropy outside never decreases.
    Sakharov 1967: a matter excess needs baryon number broken, C and CP broken, and a departure from equilibrium.
    Planck 2018 VI, Table 2: Omega_b h^2, read as the baryon-to-photon ratio eta_B = n_b/n_gamma.

On the raster (modem.screen.raster) one tick is S = M H; with the meetings of run 2719 that are their own inverse and their own
conjugate (raster.BothWaysRaster: 'pass_both', 'fuse_both') the reversal Theta carries the run back into a run forward
exactly. The start S0 is the source: all 240 roots of E8 on one pixel (raster.Raster.add_source). Two coarse-grained
counts of what the raster shows, stated before any computation:
    K(t) = the number of occupied pixels                                     (raster.occupied_pixels)
    H(t) = - sum_x (n_x/N) ln(n_x/N), n_x chronons shown on pixel x         (raster.occupation_entropy)
K(0) = 1 and H(0) = 0 at the source. The run back from the start is unstep^n S0 (= Theta^-1 step^n Theta S0, 2719).

The wall's count is the modem's marks (modem.modem.Modem.marks, run 2417): a look that reads a meeting writes one.

Run:  PYTHONPATH=src/python python src/python/physics/tests/modem/modulation/test_one_arrow.py
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction as F
from typing import Callable

import numpy as np

from physics.math import alphabet
from physics.data import codata, planck
from physics.modem.screen import raster as E
from physics.modem.modulation.loop import DAY
from physics.tests.machine import test_cpt as CPT
from physics.tests.targets import expected_failure, run_module
from physics.observer.universe import Universe
from physics.modem.screen import raster_meetings as MP

N = 30                       # ticks each way: a day
L = 64
CENTRE = (L // 2, L // 2)    # P (x -> -x mod L) keeps it
BOTH = ('pass_both', 'fuse_both')
EVERY = (True, 'pass', 'fuse', 'light', 'pass_both', 'fuse_both')


def _source(meet: bool | str) -> MP.Raster:
    """the source at the centre: all 240 roots on one pixel; the rules of run 2719 on a BothWaysRaster (it runs the
    raster's own rules unchanged)"""
    p = MP.BothWaysRaster(L, 'ii')
    p.meet = meet
    p.add_source(CENTRE)
    return p


def _high(meet: bool | str, seed: int = 11) -> MP.Raster:
    """a high start: 240 chronons at random pixels and roots"""
    p = MP.BothWaysRaster(L, 'ii')
    p.meet = meet
    p.add_gas(240, seed=seed)
    return p


def _counts(make: Callable[[], MP.Raster], n: int = N) -> dict[int, tuple[int, float]]:
    """(K, H) at every t in [-n, n]: forward by step, backward by unstep, both from the start"""
    out: dict[int, tuple[int, float]] = {}
    for direction in (1, -1):
        p = make()
        out[0] = (MP.occupied_pixels(p), MP.occupation_entropy(p))
        for k in range(1, n + 1):
            p.step() if direction > 0 else p.unstep()
            out[direction * k] = (MP.occupied_pixels(p), MP.occupation_entropy(p))
    return out


# ------------------------------------------------------------------------------------------------ 1. the beginning

def test_target_the_arrow_grows_from_the_start_both_ways() -> None:
    """The target (Boltzmann; Penrose's past hypothesis): with rules that run back exactly (Theta keeps them, CPT whole),
    the coarse-grained counts grow away from a low start in both directions of time: from the source, K(t) > K(0) and
    H(t) > H(0) at every t != 0 in [-30, 30], and their mean over each side lies well above the start."""
    for meet in BOTH:
        c = _counts(lambda: _source(meet))
        k0, h0 = c[0]
        assert (k0, h0) == (1, 0.0), meet
        assert all(c[t][0] > k0 and c[t][1] > h0 for t in c if t != 0), meet
        for side in (range(1, N + 1), range(-N, 0)):
            assert sum(c[t][0] for t in side) / N > 10 * k0, meet


def test_target_loschmidt_the_reversed_state_runs_back_to_the_start() -> None:
    """The target (Loschmidt 1876): reversing a grown state with Theta and running the rules forward brings it back to
    the start exactly, Theta step^n Theta (step^n S0) = S0, and the counts fall to the start's along that run: the
    rules allow the fall; the rise comes from the start."""
    for meet in BOTH:
        s0 = _source(meet)
        p = E.copy_raster(s0)
        p.step(N)
        grown = MP.occupied_pixels(p)
        q = MP.reverse_both(p)
        ks = [MP.occupied_pixels(q)]
        for _ in range(N):
            q.step()
            ks.append(MP.occupied_pixels(q))
        back = MP.reverse_both(q)
        assert CPT._seen(back)[:2] == CPT._seen(s0)[:2] and back.t == s0.t, meet
        assert ks[0] == grown and ks[-1] == 1 and grown > 1, meet


@expected_failure("prediction 2 of run 2721 failed for 'fuse_both': K(-t) = K(t) at every t, but H(-8) - H(8) = 0.0137 "
                  "nats: unstep^8 S0 is read after the boundary meeting of its tick is undone (240 shown), step^8 S0 "
                  "after it is done (238 shown, a fusion at tick 8). With the boundary meeting applied the counts agree "
                  "exactly (test_the_counts_are_symmetric_with_the_boundary_meeting); 'pass_both' moves no chronon "
                  "on or off and holds as predicted")
def test_the_counts_are_symmetric_about_the_start() -> None:
    """Prediction 2 of run 2721, as written before computing: Theta S0 is the source again (c = 0, the 240 roots
    permuted by c0, the pixel moved by the raster map), the raster is periodic and the rules treat the chronons alike:
    K(-t) = K(t) and H(-t) = H(t) exactly, and the run back from the start has the counts of the run forward from
    Theta S0."""
    for meet in BOTH:
        c = _counts(lambda: _source(meet))
        assert all(c[-t][0] == c[t][0] and abs(c[-t][1] - c[t][1]) < 1e-12 for t in range(N + 1)), meet
        q = MP.reverse_both(_source(meet))
        for t in range(1, N + 1):
            q.step()
            assert MP.occupied_pixels(q) == c[-t][0], (meet, t)


def test_the_counts_are_symmetric_with_the_boundary_meeting() -> None:
    """The symmetry, exactly: a tick's state sits on its boundary meeting, read after it going forward and before it
    going back (Theta = Theta_0 M, 2719). With the meeting applied to the state run back, the counts are those of the
    run forward from the start and of the run forward from Theta S0, at every t in [1, 30], K and H."""
    for meet in BOTH:
        f, back, q = _source(meet), _source(meet), MP.reverse_both(_source(meet))
        for t in range(1, N + 1):
            f.step()
            back.unstep()
            q.step()
            m = E.copy_raster(back)
            m._meeting(False)
            kh = [(MP.occupied_pixels(x), MP.occupation_entropy(x)) for x in (f, m, q)]
            assert kh[0][0] == kh[1][0] == kh[2][0], (meet, t)
            assert abs(kh[0][1] - kh[1][1]) < 1e-12 and abs(kh[0][1] - kh[2][1]) < 1e-12, (meet, t)


def test_target_poincare_the_free_hop_returns_at_sixty() -> None:
    """The target (Poincare 1890; Zermelo's objection 1896): a bounded reversible motion returns arbitrarily near its
    start. On the raster the free hop returns exactly: w^60 = 1 on the roots, and in sixty ticks every chronon of class
    sigma moves by its class's drift d_sigma (raster.D60), so the source comes back as five pixels, K(60 k) = 5, at
    every whole period, and the counts in between repeat."""
    p = _source(False)
    ks = []
    for _ in range(3 * 60):
        p.step()
        ks.append(MP.occupied_pixels(p))
    assert (E.TICK_PERM[np.arange(240)] != np.arange(240)).any()
    assert ks[59] == ks[119] == ks[179] == 5
    assert (p.root == np.arange(240)).all()


@expected_failure("from the source the coarse count at whole periods stays far from the high start's: K(60 k) for "
                  "k = 1, 2, 3 is 21, 21, 23 ('pass_both') and 9, 9, 9 ('fuse_both') against about 232 for 240 "
                  "chronons at random: the free hop returns at sixty (Poincare, test_target_poincare_...), and from the "
                  "source the meetings are rare (14 passes, 2 fusions in a day), so they scramble the return slowly "
                  "('pass_both') or not at all ('fuse_both'). The arrow from the start lives within a period")
def test_target_boltzmann_the_count_approaches_equilibrium() -> None:
    """The target (Boltzmann's H theorem 1872, 1896): from a low start the coarse-grained count approaches its
    equilibrium value and stays near it: K at the whole periods 60, 120, 180 from the source comes within ten per cent
    of the count of a high start (240 chronons at random on the raster), for both rules that run back exactly."""
    for meet in BOTH:
        k_high = MP.occupied_pixels(_high(meet))
        p = _source(meet)
        for k in range(1, 4):
            p.step(60)
            assert MP.occupied_pixels(p) >= 0.9 * k_high, (meet, k)


def test_a_high_start_has_no_arrow() -> None:
    """From a high start (240 chronons at random on the 64 x 64 raster) the counts run alike in both directions: the
    means of K forward and backward lie within two per cent of the start's of each other (0.9 per cent passing both
    ways, 0.6 fusing both ways) and every K within six per cent of the start's (fusing both ways, since run 2853 on any
    root, falls 232 to 223 forward and to 219 backward, as many fuse): the same rules, no arrow; the arrow of the
    source is the start's."""
    for meet in BOTH:
        c = _counts(lambda: _high(meet))
        k0 = c[0][0]
        forward = [c[t][0] for t in c if t > 0]
        backward = [c[t][0] for t in c if t < 0]
        assert abs(sum(forward) / len(forward) - sum(backward) / len(backward)) <= 0.02 * k0, meet
        assert all(abs(c[t][0] - k0) <= 0.06 * k0 for t in c), meet


def test_the_counts_on_the_start() -> None:
    """The counts themselves: K and H of the source, of two chronons on two pixels (H = ln 2) and of a raster whose
    chronons are all hidden but one."""
    p = _source(False)
    assert MP.occupied_pixels(p) == 1 and MP.occupation_entropy(p) == 0.0
    q = MP.Raster(8, 'ii')
    q.add([(1, 1), (2, 2)], [0, 1])
    assert MP.occupied_pixels(q) == 2 and abs(MP.occupation_entropy(q) - math.log(2)) < 1e-15
    q.on = np.array([True, False])
    assert MP.occupied_pixels(q) == 1 and MP.occupation_entropy(q) == 0.0


# ------------------------------------------------------------------------------------------------ 2. the wall

def _pair_that_meets(meeting: str) -> Universe:
    """an electron and a positron sent to one place in a slot where they meet within a day (modem.screen.chronons's rule)"""
    for slot in range(10):
        u = Universe.new(depths=(0.0, 0.5), meeting=meeting)
        u.prepare("electron", "e-", slot=slot)
        u.prepare("positron", "e+", slot=slot)
        u.run(DAY)
        if u.machine.events:
            return u
    raise AssertionError(f"no slot meets under {meeting!r}")


def _wall_run(meeting: str) -> tuple[list[int], int]:
    """The machine run forward a day unread, then back to its start one tick at a time with both observers looking at
    every tick, then forward a day again, looking at every tick: the mark count after every operation, and how many
    marks were written while the machine ran back."""
    from physics.modem.screen import chronon_meetings as WM
    assert meeting in WM.MEETINGS
    u = _pair_that_meets(meeting)
    counts = [len(u.modem.marks)]
    seen = list(u.modem.marks)
    while u.machine.t > 0:
        for o in u.observers:
            o.look(u.modem, 0, u.machine.t)
            counts.append(len(u.modem.marks))
            assert u.modem.marks[:len(seen)] == seen
            seen = list(u.modem.marks)
        u.modem.places.unstep(1)                      # the machine alone runs back (the universe would refuse)
        counts.append(len(u.modem.marks))
    written_back = len(u.modem.marks)
    for _ in range(DAY):
        u.modem.places.step(1)
        for o in u.observers:
            o.look(u.modem, 0, u.machine.t)
            counts.append(len(u.modem.marks))
            assert u.modem.marks[:len(seen)] == seen
            seen = list(u.modem.marks)
    return counts, written_back


def test_target_the_wall_only_adds() -> None:
    """The target (Hawking's area theorem 1971 in the wall's form, the package's premise P4: the record of a horizon
    never decreases): the modem's mark count never decreases under the one rule that writes to it (a look that reads
    a meeting), with the machine run forward and run back, for every meeting rule of modem.screen.chronon_meetings; and the wall
    adds whichever way the machine runs: marks are written while the machine runs back."""
    from physics.modem.screen import chronon_meetings as WM
    for meeting in WM.MEETINGS:
        counts, written_back = _wall_run(meeting)
        assert all(b >= a for a, b in zip(counts, counts[1:])), meeting
        assert written_back > 0, meeting


def test_target_the_generalised_second_law_on_the_evaporation() -> None:
    """The target (Bekenstein 1974; Hawking 1975): the dark sphere's entropy A/4 plus the entropy of what it radiated
    never decreases along its evaporation, though its area falls (Hawking's classical theorem, which needs no quantum,
    is broken by the evaporation, as in nature). The package's sphere entropy S = TURN * 2 M^2 (first law) along
    M(t) = (M0^3 - 3 C t/TURN)^(1/3), the radiation carrying (4/3) of each loss (the radiated whole counts)."""
    from physics.observer.spacetime import evaporation as V, horizons
    turn = alphabet.turn()
    M0 = F(1)
    s_bh = lambda m: float(V.sphere_entropy_over_turn(F(m))) * turn
    r = V.radiated_entropy_over_sphere_loss()
    life = V.lifetime(M0)
    ts = [life * k / 200 for k in range(200)]
    ms = [V.mass_at(M0, t) for t in ts]
    total = [s_bh(m) + r * (s_bh(M0) - s_bh(m)) for m in ms]
    areas = [float(horizons.area_over_pi(F(m))) for m in ms]
    assert all(b >= a for a, b in zip(total, total[1:]))
    assert total[-1] > total[0]
    assert all(b < a for a, b in zip(areas, areas[1:]))


@expected_failure("the package has no count that is both a horizon's area and written by marks: the modem's marks "
                  "(run 2417) are a list of meetings read, tied to no area; the dark sphere's area A = 16 pi M^2 "
                  "(observer.spacetime.horizons) is a function of M with no rule of the machine that writes it (WAL-200 open)")
def test_target_the_walls_count_is_the_horizons_area() -> None:
    """The target (Bekenstein 1973: a horizon's area counts its entropy, A/4 in Planck units; Hawking 1971: it never
    decreases): the wall's count is a horizon's area, so the area read from the modem's marks never decreases along a
    run, forward and back, and the dark sphere's A/4 is that count."""
    from physics.observer.spacetime import horizons
    u = _pair_that_meets("annihilate")
    areas = []
    for o in u.observers:
        o.look(u.modem, 0, u.machine.t)
        areas.append(horizons.area_of_marks(u.modem.marks))            # type: ignore[attr-defined]
    assert all(b >= a for a, b in zip(areas, areas[1:]))


# ------------------------------------------------------------------------------------------------ 3. Sakharov

def eta_b_measured() -> tuple[float, float]:
    """The target: eta_B = n_b/n_gamma from Planck 2018 VI's Omega_b h^2 (TT,TE,EE+lowE+lensing+BAO), with
        n_b = Omega_b h^2 * 3 H100^2/(8 pi G m_p),   n_gamma = (2 zeta(3)/pi^2) (k T0/(hbar c))^3,
    H100 = 100 km/s/Mpc (the definition of h), T0 from Fixsen 2009 (physics.data.planck), G, m_p, k, hbar, c from
    CODATA (physics.data.codata); the mass per baryon taken as the proton's. Borrowed law: config's
    law_baryon_to_photon, read in observer.cosmos.baryon_to_photon. (value, 68 per cent error)."""
    from scipy.special import zeta
    G = codata.value('Newtonian constant of gravitation')[0]
    mp = codata.value('proton mass')[0]
    k = codata.value('Boltzmann constant')[0]
    hbar = codata.value('reduced Planck constant')[0]
    c = codata.value('speed of light in vacuum')[0]
    T0 = planck.cmb('T0')[0]
    h100 = 1e5 / planck.mpc()
    from physics.observer import cosmos
    per_omega = cosmos.baryon_to_photon(1.0, G, mp, k, T0, hbar, c, h100, float(zeta(3)))
    ob, up, down = planck.table2('omega_b')
    return per_omega * ob, per_omega * max(up, down)


def _baryons_from_the_source(meet: bool | str, n: int = N) -> list[F]:
    """B at every tick of the run from the source at the centre, forward then back from the start"""
    out = []
    for direction in (1, -1):
        p = _source(meet)
        out.append(MP.baryon_number(p))
        for _ in range(n):
            p.step() if direction > 0 else p.unstep()
            out.append(MP.baryon_number(p))
    return out


@expected_failure("no rule of the raster breaks CP (run 2719: C = -1 is central in W(E8), every meeting built from E8's "
                  "reflections and conditions even in alpha commutes with it), so from a CP-even start B stays 0 and "
                  "eta_B = 0 by construction. A CP-odd rule needs a choice that tells alpha from -alpha beyond W(E8): "
                  "the raster's one such table is the charge's sign (raster._SIGN, light's hidden root), and the shared i "
                  "(CRY-857) is the other place one could come from")
def test_target_the_matter_excess() -> None:
    """The target (Sakharov 1967; Planck 2018 VI): from a start with no excess (the source: every root and its
    opposite) some rule of the raster makes one, eta_B = |B|/N_gamma (N_gamma the chronons shown on light's roots
    +-u2) within three errors of the measured 6.13e-10."""
    eta, err = eta_b_measured()
    assert 0 < err < eta / 10                                                 # the target is well measured
    got = []
    for meet in EVERY:
        p = _source(meet)
        p.step(N)
        got.append(MP.baryon_to_photon(p))
    assert any(abs(g - eta) < 3 * err for g in got)


def test_a_cp_even_start_makes_no_excess() -> None:
    """Sakharov's second condition at work: the source at the centre is CP-even (C permutes the 240 roots, P keeps the
    centre pixel), CP is exact, so B = 0 at every tick of the day forward and back, for every rule of the raster."""
    for meet in EVERY:
        assert all(b == 0 for b in _baryons_from_the_source(meet)), meet


def test_which_meetings_break_baryon_number() -> None:
    """Sakharov's first condition is met by a meeting: B is not linear in the roots (math.kind.invariants), and on a
    gas of 400 (3000 for light) over 24 ticks it changes under the turning meeting, as (a, b) -> (-b, -a) does for a
    quark meeting a lepton (1/3 -> -1/3; predicted), under both passings (not predicted) and, since fusion makes any
    root (run 2853), under fusion and fusion both ways: a quark and a lepton become one root; annihilation to light
    keeps it."""
    broken = set()
    for meet in EVERY:
        p = MP.BothWaysRaster(32, 'ii')
        p.meet = meet
        p.add_gas(3000 if meet == 'light' else 400, seed=5)
        b0 = MP.baryon_number(p)
        for _ in range(24):
            p.step()
            if MP.baryon_number(p) != b0:
                broken.add(meet)
    assert broken == {True, 'pass', 'pass_both', 'fuse', 'fuse_both'}


def test_c_alone_is_broken_by_the_hop_and_cp_is_kept() -> None:
    """C alone is no symmetry of the step (g(-a) = -g(a): every move reversed unless P comes with it); CP is
    (run 2718): on a free gas, C(step^n S) and step^n C(S) differ on most chronons, CP(step^n S) and step^n CP(S) on none."""
    p = MP.Raster(32, 'ii')
    p.add_gas(400, seed=5)
    for x, want_equal in ((MP.conjugate, False), (CPT._cp, True)):
        a = E.copy_raster(p)
        a.step(N)
        b = x(p)
        b.step(N)
        assert (CPT._seen(x(a)) == CPT._seen(b)) is want_equal


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
