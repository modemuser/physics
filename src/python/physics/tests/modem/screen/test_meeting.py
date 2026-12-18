"""Every meeting is the modem's, and a meeting's light is what the vacuum does not see (run 2743).

The owner, 16 Dec: the bracket [E_a, E_b] is math; finding two chronons at one place is the modem's (places are the
modem's); the event is the observer's; so the machine only ticks (the target itself: tests/test_sides.py::
test_the_machine_only_ticks). Here the modem's meeting (physics.modem.screen.meeting), the targets first, each with its source
(written first and seen red; tests/targets.py marks what is not reached):

1. e+ e- -> gamma*, Z* (Weinberg 1967; the PDG's electroweak review): two opposite roots meet in H_a = [E_a, E_-a];
   with the tick's vacuum (run 2744: a neutral Higgs root's orbit under w^6) the meeting's light is the part of H_a the
   vacuum does not see. It lies along the photon A with amplitude e Q(a), e^2 = g^2 sin^2 theta_W = 3/4, and the
   massive part of the Standard Model's plane is the Z, amplitude (g/cos theta_W)(T3 - sin^2 theta_W Q),
   (g/cos)^2 = 16/5, at m_Z^2 = 4/5 (m_W^2 = 1/2: rho = 1).
2. The massless neutral gauge bosons are the photon and the two neutral gluons (QED and QCD unbroken): the directions
   the vacuum does not see are exactly span(A, G3, G8); W3 (the machine's light until now, H_(u2)) is not among them.
3. PDG S056: e+ e- reach no neutral boson but the photon and the Z below the Z' limits (3.9 TeV and up): the rest of
   H_a goes to the ring's four Cartan directions, all massive, and none of it mixes into the light or the Z; their
   scale above the PDG's floor is the target (an expected failure: the tick's vacuum puts them at the weak scale).
4. The bracket's fusion, [E_a, E_b] = N_(a,b) E_(a+b) where a + b is a root (Chevalley; N = +-1 on E8): two alone at
   one place fuse; charge, weight and colour are kept, and C commutes with it. Wired into the found meeting (config
   meeting_rules = 'found'): on the raster two bare chronons alone on a pixel with a + b a root fuse, the one held hidden
   on the pixel, and a fused one alone on the pixel of the one it holds splits (an involution on the tick's boundary:
   a step back and Theta run it back, CPT as Lueders and Pauli); in the chronons the first takes a + b and the other ends.
5. Kept at every meeting: weight (the sum of the two roots), charge, the norm |H_a|^2 = 2 split among the channels;
   C (a -> -a) gives the conjugate light with the same shares.
"""
from __future__ import annotations

import sys
from fractions import Fraction

from physics.observer import dictionary
from physics.math import e8
from physics.data import pdg
from physics.math.e8 import Root
from physics.tests.targets import expected_failure, run_module

F = Fraction
Z_PRIME = ("S056Z1C", "S056ZCH", "S056ZPS", "S056ZET")   # the PDG's Z' mass limits: SSM, chi, psi, eta


def _MT():
    from physics.modem.screen import meeting as MT
    return MT


def _vacuum() -> dict:
    """the tick's vacuum (run 2744): a neutral Higgs root's orbit under w^6, equal weights; which root condenses is the
    caller's (the dictionary names it)"""
    v = min(r for r in dictionary.higgs_roots() if dictionary.reading(r).charge == 0)   # no pick by list order (run 2796)
    return _MT().tick_vacuum(v)


def _n2(v) -> Fraction:
    return dictionary._form(v, v)


def _unit_share(x, h) -> Fraction:
    """<x, h>^2 / |h|^2: the squared amplitude of x on the unit direction h"""
    return dictionary._form(x, h) ** 2 / _n2(h)


def _span_equal(us, vs) -> bool:
    import numpy as np
    a = np.array([[float(t) for t in u] for u in us])
    b = np.array([[float(t) for t in v] for v in vs])
    r = np.linalg.matrix_rank
    return r(a) == r(b) == r(np.vstack([a, b]))


def _fermions():
    return [(f, a) for f in ("e", "u", "d", "nu(e)") for a in dictionary.fermion_roots(f)]


# ---------------------------------------------------------------- 1. e+ e- -> light and Z

def test_an_opposite_pair_meets_in_light_along_the_photon_with_amplitude_e_q() -> None:
    """e+ e- -> gamma*: the meeting's light (the part of H_a the vacuum does not see) has amplitude e Q(a) on the unit
    photon, e^2 = 3/4, on every electron, quark and neutrino root; on colourless roots it is along A alone"""
    MT, A, vac = _MT(), dictionary.neutral()["photon"], _vacuum()
    e2 = 2 * dictionary.weinberg_angle()
    assert e2 == F(3, 4)
    for f, a in _fermions():
        s = MT.split(a, vac)
        assert _unit_share(s.light, A) == e2 * dictionary.reading(a).charge ** 2, (f, a)
        if f in ("e", "nu(e)"):
            assert _n2(s.light) == _unit_share(s.light, A), (f, a)       # along A only


def test_the_massive_part_of_the_plane_is_the_z_by_the_neutral_current() -> None:
    """e+ e- -> Z*: the massive part of H_a in the Standard Model's Cartan (the tick's periods 1, 2, 3) is along Z with
    squared amplitude (g/cos theta_W)^2 (T3 - sin^2 theta_W Q)^2, (g/cos)^2 = 16/5, at mass^2 4/5 (m_Z^2 of run 2744)"""
    MT, Z, vac, s2 = _MT(), dictionary.neutral()["Z"], _vacuum(), dictionary.weinberg_angle()
    for f, a in _fermions():
        s = MT.split(a, vac)
        x = dictionary.reading(a)
        assert _n2(s.heavy) == F(16, 5) * (x.weak_isospin - s2 * x.charge) ** 2, (f, a)
        if any(s.heavy):
            assert dictionary.parallel(s.heavy, Z) and MT.mass2(s.heavy, vac) == F(4, 5), (f, a)


def test_the_meeting_reads_its_light_from_the_vacuum_not_from_the_w_pair() -> None:
    """the light of an electron pair is not H_(u2) (the W pair's direction, W3): it is the photon, whatever neutral
    Higgs root's orbit is the vacuum (the light does not depend on the choice, run 2742)"""
    MT, A, W3 = _MT(), dictionary.neutral()["photon"], dictionary.neutral()["W3"]
    for v in [r for r in dictionary.higgs_roots() if dictionary.reading(r).charge == 0]:
        for a in dictionary.fermion_roots("e"):
            light = MT.split(a, MT.tick_vacuum(v)).light
            assert dictionary.parallel(light, A) and not dictionary.parallel(light, W3)


# ---------------------------------------------------------------- 2. the massless directions

def test_the_directions_the_vacuum_does_not_see_are_the_photon_and_the_neutral_gluons() -> None:
    """QED and QCD unbroken: of E8's eight Cartan directions the tick's vacuum leaves exactly three massless, span(A, G3,
    G8); W3 and B are not massless"""
    MT, n = _MT(), dictionary.neutral()
    m = MT.massless(_vacuum())
    assert len(m) == 3
    assert _span_equal(m, [n["photon"], n["neutral gluon 3"], n["neutral gluon 8"]])
    assert not _span_equal(m, list(m) + [n["W3"]]) and not _span_equal(m, list(m) + [n["B"]])


# ---------------------------------------------------------------- 3. the ring

def test_the_ring_part_goes_wholly_to_the_rings_massive_modes() -> None:
    """the vacuum's Cartan mass matrix keeps the ring (period 5) apart from the light and the Z (no mixing, run 2744),
    and every ring direction is massive: the ring part of H_a never shows as light"""
    MT, vac = _MT(), _vacuum()
    assert MT.ring_mixes_with_the_rest(vac) is False
    assert all(m > 0 for m in MT.ring_masses2(vac))
    for f, a in _fermions():
        s = MT.split(a, vac)
        assert dictionary._form(s.light, s.ring) == 0 and dictionary._form(s.heavy, s.ring) == 0, (f, a)


def _z_prime_floor() -> float:
    lims = [pdg.limit(k) for k in Z_PRIME]
    return min(m.value for m in lims) / (pdg.mass("S044").value / 1000)


def _ring_over_z() -> list[float]:
    MT, vac = _MT(), _vacuum()
    return sorted(m / float(F(4, 5)) for m in MT.ring_masses2(vac))


@expected_failure(lambda: "the tick's vacuum puts the ring's channels at m^2/m_Z^2 = "
                  + ", ".join(f"{x:.4f}" for x in _ring_over_z())
                  + f", below the Z itself; the PDG's Z' floor is ({_z_prime_floor():.1f})^2: an electron pair's "
                  "meeting reaches four neutral bosons the PDG does not see (its ring part, 6/5 or 4/5 of |a|^2)")
def test_below_the_ring_scale_only_the_light_and_the_z_come_out() -> None:
    """PDG S056 (Z'_SSM > 5.15 TeV, ..., Z_eta > 3.9 TeV): e+ e- below the Z' limits reach the photon and the Z only;
    every other channel of an electron pair's meeting lies above (limit/m_Z)^2 m_Z^2"""
    assert min(_ring_over_z()) > _z_prime_floor() ** 2


# ---------------------------------------------------------------- 4. the bracket's fusion

def test_the_brackets_fusion_is_the_modems_meeting_where_the_sum_is_a_root() -> None:
    """Chevalley: [E_a, E_b] = N E_(a+b) with N = +-1 exactly when a + b is a root (<a, b> = -1); the modem's fusion of
    two at one place gives a + b, keeping charge, weight sum and colour; nothing fuses when a + b is not a root"""
    MT = _MT()
    n = 0
    for a in e8.ROOTS:
        for b in e8.ROOTS:
            out = MT.fuse(a, b)
            s = Root(tuple(x + y for x, y in zip(a, b)))
            if e8.inner(a, b) == -1:
                N, c = out
                assert N in (1, -1) and c == s
                ra, rb, rc = dictionary.reading(a), dictionary.reading(b), dictionary.reading(c)
                assert rc.charge == ra.charge + rb.charge
                n += 1
            else:
                assert out is None
    assert n == 240 * 56


def test_c_commutes_with_the_fusion() -> None:
    """CPT for the new rule, C = -1 (central in W(E8)): fuse(-a, -b) = (+-N, -(a + b)): the conjugate pair fuses to the
    conjugate root"""
    MT = _MT()
    for a in e8.ROOTS[:40]:
        for b in e8.ROOTS:
            out = MT.fuse(a, b)
            if out is None:
                continue
            N2, c2 = MT.fuse(Root(tuple(-x for x in a)), Root(tuple(-x for x in b)))
            assert c2 == Root(tuple(-x for x in out[1])) and abs(N2) == 1


# ---------------------------------------------------------------- 5. kept; C

def test_the_meeting_keeps_weight_and_the_norm_of_h_a() -> None:
    """two opposite roots carry weight nought in and the Cartan carries weight nought out; the channels are orthogonal
    and their squared amplitudes add to |H_a|^2 = <a, a> = 2 on every root"""
    MT, vac = _MT(), _vacuum()
    for a in e8.ROOTS:
        s = MT.split(a, vac)
        parts = (s.light, s.heavy, s.ring)
        assert sum((_n2(p) for p in parts), F(0)) == 2, a
        assert dictionary._form(s.light, s.heavy) == 0
        assert tuple(sum(p[i] for p in parts) for i in range(8)) == tuple(F(x) for x in a)


def test_c_gives_the_conjugate_light_with_the_same_shares() -> None:
    """C: the pair (-a, a) meets in H_(-a) = -H_a: every channel negated (the photon is C-odd), the shares the same; the
    conjugate vacuum leaves the same directions massless"""
    MT, vac = _MT(), _vacuum()
    cvac = {Root(tuple(-x for x in v)): c for v, c in vac.items()}
    assert _span_equal(MT.massless(cvac), MT.massless(vac))
    for a in e8.ROOTS[:60]:
        s, t = MT.split(a, vac), MT.split(Root(tuple(-x for x in a)), vac)
        assert t.light == tuple(-x for x in s.light) and t.heavy == tuple(-x for x in s.heavy)
        assert t.ring == tuple(-x for x in s.ring)


# ------------------------------------------------------------------------------------------------ the fusion on the raster
def _fusing_raster(L: int = 32):
    """Two bare chronons alone on one pixel whose roots add to a root (<a, b> = -1), the raster under the found rule."""
    from physics.modem.screen import raster as E
    from physics.modem.screen import raster_meetings as MP
    import numpy as np
    p = MP.Raster(L, 'ii')
    p.meet = True
    a = next(i for i in range(240) if (E.PROD[i] == -1).any())
    b = int(np.nonzero(E.PROD[a] == -1)[0][0])
    p.add([(L // 2, L // 2), (L // 2, L // 2)], [a, b])
    return p, a, b


def test_the_rasters_found_meeting_fuses_by_the_bracket() -> None:
    """Chevalley's [E_a, E_b] = N E_(a+b) on the raster under the found rule (config meeting_rules = 'found'): two bare
    chronons alone on a pixel with a + b a root become one shown chronon a + b and one held (not shown, not moving);
    the shown root is the sum, so charge is kept; a fused chronon alone on the pixel of the one it holds splits."""
    from physics import config
    from physics.modem.screen import raster as E
    with config.override(meeting_rules='found'):
        p, a, b = _fusing_raster()
        q0 = int(E.CHARGE[a]) + int(E.CHARGE[b])
        p.step(1)
        assert p.on is not None and int(p.on.sum()) == 1
        shown = int(p.root[p.on][0])
        assert int(E.CHARGE[shown]) == q0
        assert tuple(int(v) for v in e8.ROOTS[shown]) == tuple(int(v) for v in e8.ROOTS[int(E.TICK_PERM[E.REFL[b, a]])])
        splits = 0
        for _ in range(60):
            n_on = int(p.on.sum())
            p.step(1)
            splits += n_on == 1 and int(p.on.sum()) == 2
        assert splits > 0


def test_the_found_fusion_runs_back_exactly() -> None:
    """The found fusion is part of the meeting on the tick's boundary, an involution: a fusing raster stepped forward a
    day and back is its start exactly (roots, places, what is held)."""
    from physics import config
    import numpy as np
    with config.override(meeting_rules='found'):
        p, a, b = _fusing_raster()
        r0, c0 = p.root.copy(), p.c.copy()
        p.step(30)
        p.unstep(30)
        assert p.on is not None and bool(np.all(p.on))
        assert (p.root == r0).all() and (p.c == c0).all()


def test_cpt_the_rasters_reversal_runs_the_found_fusion_back() -> None:
    """Lueders 1954, Pauli 1955: CPT whole for the found fusion. The raster's reversal Theta (meeting_raster.reverse,
    either sign of c0) carries the run back into a run forward, theta(unstep^n S) = step^n theta(S), for a fusing pair
    and for twelve fusing pairs at random places (no opposites: the found light's CPT on a gas is its own expected
    failure, tests/machine/test_found_meetings.py)."""
    from physics import config
    from physics.modem.screen import raster as E
    from physics.modem.screen import raster_meetings as MP
    import numpy as np

    def seen(p):
        return (p.pixels().tolist(), p.root.tolist(), None if p.on is None else p.on.tolist())

    with config.override(meeting_rules='found'):
        g = MP.Raster(16, 'ii')
        g.meet = True
        rng = np.random.default_rng(3)
        for _ in range(12):
            a = int(rng.integers(0, 240))
            b = int(rng.choice(np.nonzero(E.PROD[a] == -1)[0]))
            x, y = (int(v) for v in rng.integers(0, 16, 2))
            g.add([(x, y), (x, y)], [a, b])
        for s in (_fusing_raster()[0], g):
            s.step(24)
            ok = False
            for sign in (1, -1):
                back = E.copy_raster(s)
                back.unstep(24)
                fwd = MP.reverse(s, sign)
                fwd.step(24)
                ok = ok or seen(MP.reverse(back, sign)) == seen(fwd)
            assert ok


def test_the_chronons_found_meeting_fuses_by_the_bracket_and_runs_back() -> None:
    """In the chronons under the found rule two bare chronons handed in at one place with a + b a root fuse: the first
    takes a + b, the other ends ('fuse'); the total root is kept, and a step back gives both again."""
    from physics import config
    from physics.bus import MeetFrame
    from physics.modem.screen import chronons as W
    from physics.modem.screen import chronon_meetings as WM
    with config.override(meeting_rules='found'):
        a = next(r for r in e8.ROOTS if any(Root(r) @ Root(s) == -1 for s in e8.ROOTS))
        b = next(s for s in e8.ROOTS if Root(a) @ Root(s) == -1)
        w = W.Chronons()
        w.add([a, b])
        w.step(1)
        before = w.chronons[0].root + w.chronons[1].root
        ev = WM.meet(w, MeetFrame(w.t, (0, 1)))
        assert ev is not None and ev.kind == 'fuse'
        assert w.chronons[0].root == before and w.chronons[1].died == w.t
        w.step(3)
        w.unstep(4)
        assert (w.chronons[0].root, w.chronons[1].root, w.chronons[1].died) == (Root(a), Root(b), None)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
