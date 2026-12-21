"""One arrow: CPT through fusion and passing the bit (run 2719; BOT-368).

The targets (established, rule 22):
    Lueders 1954, Pauli 1955, Jost 1957: CPT is exact for every local interaction.
    Christenson, Cronin, Fitch, Turlay 1964: CP is broken (the PDG's |epsilon| of the neutral kaon, 'S013EP').
    CPLEAR 1998 (the PDG's A_T, 'S011AT', against 4 Re(epsilon), 'S011REP'): T is broken exactly as much as CP.

On the raster (modem.screen.raster; run 2718, tests/machine/test_cpt.py) one tick is S = M H, the hop and tick
    H: (x, alpha, t) -> (x + g(alpha) e_(t mod 4), w alpha, t + 1),     g(alpha) = <w alpha, theta>,
then the meeting M of two chronons on one pixel. The raster's reversal Theta_0: (x, alpha, t) -> (M x, c alpha, -t),
c = +-c0 (c0 w c0 = w^-1, w c0 theta = -theta), carries H to H^-1; with the meeting of the present tick on the
boundary, Theta = Theta_0 M, and for an involution M
    Theta S^-1 Theta^-1 = (Theta_0 M Theta_0) H,      so      T holds  <=>  Theta_0 M Theta_0 = M.
C = -1 is central in W(E8), so CP holds for every meeting built from E8's reflections and conditions even in alpha.

Two measures of a rule's breaking of a symmetry X (T or CP):
    on the raster:  the share of chronons that differ after n ticks between X(unstep^n S) and step^n X(S) (T) or between
                   X(step^n S) and step^n X(S) (CP);
    on the rule:   the share of ordered root pairs (a, b) on one pixel on which the rule and its conjugate
                   X M X^-1 differ, among those on which either acts (raster.pair_rule_defect). It is the sharper
                   one: it does not depend on the raster, its density or n, and it is zero exactly when the meeting is
                   its own conjugate, which with the hop's own reversal (2718) is the symmetry of the step.

Run:  PYTHONPATH=src/python python src/python/physics/tests/machine/test_arrow.py
"""
from __future__ import annotations

import sys
from fractions import Fraction as F
from typing import Any, Callable

import numpy as np

from physics.math import e8
from physics.data import pdg
from physics.modem.screen import raster as E
from physics.machine import tick
from physics.tests.machine import test_cpt as CPT
from physics.tests.targets import expected_failure, run_module
from physics.modem.screen import raster_meetings as MP

N = 24


def _seen(p: MP.Raster) -> tuple[Any, ...]:
    """What the raster shows, and for the raster that fuses both ways its stack of fusions."""
    return CPT._seen(p) + (None if getattr(p, 'top', None) is None else p.top.tolist(),           # type: ignore[union-attr]
                           None if getattr(p, 'below', None) is None else p.below.tolist())       # type: ignore[union-attr]


def _differ(p: MP.Raster, q: MP.Raster) -> F:
    """The share of chronons whose pixel, root, hidden root or being shown differ between p and q."""
    pa, pb = p.pixels(), q.pixels()
    d = (pa != pb).any(1) | (p.root != q.root)
    for name in ('hid', 'on'):
        u, v = getattr(p, name), getattr(q, name)
        if u is not None or v is not None:
            d |= (np.zeros_like(d) if u is None else u) != (np.zeros_like(d) if v is None else v)
    return F(int(d.sum()), len(d))


def _gas(meet: bool | str, n: int, seed: int, cls: type = MP.Raster) -> Callable[[], MP.Raster]:
    def make() -> MP.Raster:
        p = cls(32, 'ii')
        p.meet = meet
        p.add_gas(n, seed=seed)
        return p
    return make


def _hydrogen(cls: type = MP.Raster, meet: str = 'fuse') -> Callable[[], MP.Raster]:
    def make() -> MP.Raster:
        h = CPT._hydrogen()
        p = cls(h.L, h.layout)
        p.meet = meet
        p.add(h.origin, h.root)
        return p
    return make


OLD: dict[str, dict[str, Callable[[], MP.Raster]]] = {
    'fusion': {'a fusing gas': _gas('fuse', 1500, 3), 'hydrogen at its first tick': _hydrogen()},
    'passing': {'a gas passing the bit': _gas('pass', 400, 5)},
}
BOTH: dict[str, dict[str, Callable[[], MP.Raster]]] = {
    'fusion both ways': {'a fusing gas': _gas('fuse_both', 1500, 3, MP.BothWaysRaster),
                         'hydrogen at its first tick': _hydrogen(MP.BothWaysRaster, 'fuse_both')},
    'passing at the boundary': {'a gas passing the bit': _gas('pass_both', 400, 5, MP.BothWaysRaster)},
}


def _reversal(p: MP.Raster, sign: int) -> MP.Raster:
    return MP.reverse_both(p, sign) if isinstance(p, MP.BothWaysRaster) else MP.reverse(p, sign)


def t_share(make: Callable[[], MP.Raster], sign: int = 1, n: int = N) -> F:
    """T broken on the raster: the share of chronons that differ between Theta(unstep^n S) and step^n Theta(S)."""
    p = CPT._forward(make, n)
    q = _reversal(p, sign)
    q.step(n)
    return _differ(_reversal(CPT._back(p, n), sign), q)


def cp_share(make: Callable[[], MP.Raster], n: int = N) -> F:
    """CP broken on the raster: the share of chronons that differ between CP(step^n S) and step^n CP(S)."""
    p = CPT._forward(make, 7)
    q = E.copy_raster(p)
    q.step(n)
    x = CPT._cp(p)
    x.step(n)
    return _differ(CPT._cp(q), x)


def cpt_share(make: Callable[[], MP.Raster], sign: int = 1, n: int = N) -> F:
    """CPT broken on the raster: the share of chronons that differ between CP Theta(unstep^n S) and step^n CP Theta(S)."""
    p = CPT._forward(make, n)
    q = CPT._cp(_reversal(p, sign))
    q.step(n)
    return _differ(CPT._cp(_reversal(CPT._back(p, n), sign)), q)


# ------------------------------------------------------------------------------------------------ the targets

@expected_failure("on the fusing gas (1500 chronons, 24 ticks forward and back) 286/1500 chronons differ under "
                  "Theta and under CP Theta (either sign), 0 under CP; on hydrogen at its first tick 2/2 and 0. Fusion "
                  "is not an involution: the step forward never splits, so the run back (which splits) is no run "
                  "forward; every fusion breaks T, none breaks CP (C = -1 is central in W(E8))")
def test_target_cpt_holds_for_fusion() -> None:
    """The target (Lueders, Pauli, Jost: CPT exact for every local interaction; CPLEAR: T broken as much as CP) for
    the raster's fusion: CP Theta carries the run back into a run forward, so the share of chronons that T breaks
    equals the share CP breaks, on the fusing gas and on hydrogen at its first tick."""
    for name, make in OLD['fusion'].items():
        for sign in (1, -1):
            assert cpt_share(make, sign) == 0, name
            assert t_share(make, sign) == cp_share(make), name


@expected_failure("on the passing gas (400 chronons, 24 ticks) 281/400 chronons differ under Theta and under CP "
                  "Theta (either sign), 0 under CP; on the rule T's defect is 1 (every root pair on which passing or "
                  "its reversal acts, 6272 ordered pairs each, is passed differently) and CP's 0: the reversal of "
                  "'read the bit just hopped, pass in theta' is 'read the bit about to hop, pass in w^-1 theta' "
                  "(c0 theta = -w^-1 theta)")
def test_target_cpt_holds_for_passing() -> None:
    """The target (Lueders, Pauli, Jost; CPLEAR) for passing the bit: CP Theta carries the run back into a run forward
    on the passing gas, and on the rule itself T's defect equals CP's."""
    for name, make in OLD['passing'].items():
        for sign in (1, -1):
            assert cpt_share(make, sign) == 0, name
            assert t_share(make, sign) == cp_share(make), name
    assert MP.pair_rule_defect('pass', 'T') == MP.pair_rule_defect('pass', 'CP')


def test_target_cpt_holds_for_fusion_both_ways() -> None:
    """The target (Lueders, Pauli, Jost) for the forced fusion (raster.BothWaysRaster, meet 'fuse_both': two on one pixel
    fuse as before; a fused chronon alone on the pixel of the partner it last fused with splits back, so the meeting
    is its own inverse): CP Theta carries the run back into a run forward on the fusing gas and on hydrogen, both
    signs; T and CP are each kept, so T is broken exactly as much as CP (by nothing)."""
    for name, make in BOTH['fusion both ways'].items():
        for sign in (1, -1):
            assert cpt_share(make, sign) == 0 and t_share(make, sign) == 0, name
        assert cp_share(make) == 0, name


def test_target_cpt_holds_for_passing_at_the_boundary() -> None:
    """The target (Lueders, Pauli, Jost) for the forced passing (meet 'pass_both': the root passed is v, the root of
    the bits on both sides of the boundary, see test_the_boundary_root_is_forced): CP Theta carries the run back into
    a run forward on the passing gas, both signs; on the rule T's and CP's defects are both 0."""
    for name, make in BOTH['passing at the boundary'].items():
        for sign in (1, -1):
            assert cpt_share(make, sign) == 0 and t_share(make, sign) == 0, name
        assert cp_share(make) == 0, name
    assert MP.pair_rule_defect('pass_both', 'T') == MP.pair_rule_defect('pass_both', 'CP') == 0


@expected_failure("C = -1 is central in W(E8): every meeting built from E8's reflections, sums and conditions even in "
                  "alpha commutes with C, and P with the hop; so no rule of the raster, the forced ones included, breaks "
                  "CP (0 on every raster and every rule). A CP-odd meeting needs a table read unevenly under alpha -> -alpha "
                  "(run 2722: the charge's sign _SIGN is odd and keeps CP, as HOP, BIT, SIGMA and CHARGE do)")
def test_target_cp_is_broken() -> None:
    """The target (Christenson, Cronin, Fitch, Turlay 1964; the PDG's |epsilon| = (2|eta+-| + |eta00|)/3 of the neutral
    kaon, 'S013EP', nonzero beyond its error): some meeting rule of the raster breaks CP, on the raster or on the rule."""
    eps = pdg.value('S013EP')
    assert eps.error_positive is not None and eps.value > 5 * eps.error_positive        # the target holds
    shares = [cp_share(make) for rules in (OLD, BOTH) for rasters in rules.values() for make in rasters.values()]
    rules = [MP.pair_rule_defect(r, 'CP') for r in (True, 'pass', 'pass_both')]
    assert any(s > 0 for s in shares + rules)


# ------------------------------------------------------------------------------------------------ the forced variants

def test_the_reversal_of_passing_reads_the_bit_about_to_hop() -> None:
    """c0 theta = -w^-1 theta, so <c0 a, theta> = -<a, w^-1 theta> = -<w a, theta> = -g(a): the reversal carries the
    bit just hopped to (minus) the bit about to hop, and c0 s_theta c0 = s_(w^-1 theta): the conjugate of passing reads
    the bit about to hop and passes in w^-1 theta. On the rule: raster.pair_rule('pass') conjugated by c0 is that rule."""
    w, c0 = tick.tick_matrix(), E.INVERTER
    th = np.array(e8.THETA, dtype=np.int64)
    winv_th = np.round(np.linalg.inv(w.astype(float)) @ th).astype(np.int64)
    assert (c0 @ th == -winv_th).all()
    for i in range(240):
        assert int(E.BIT[E.REVERSE_ROOT[1][i]]) == -int(E.HOP[i])
    m, mc = MP.pair_rule('pass'), MP.conjugate_pair_rule('pass', 'T')
    v = E.WINV_THETA
    pv = E.PROD[:, v]
    for a in range(240):
        for b in range(240):
            act = pv[a] + pv[b] == 0 and abs(int(pv[a])) == 1
            assert mc(a, b) == ((int(E.REFL[v, a]), int(E.REFL[v, b])) if act else (a, b))
    assert m(0, 0) == (0, 0)


def test_the_boundary_root_is_forced() -> None:
    """A meeting that passes a root v between the two, (a, b) -> (s_v a, s_v b) on <a, v> = -<b, v> = +-1, keeps a + b
    and is an involution; v built from the two bits that meet at the tick's boundary lies in span(theta, w^-1 theta);
    Theta keeps the meeting only if c0 v = +-v. Among x theta + y w^-1 theta, |x|, |y| <= 3, the roots with
    c0 v = +-v are exactly +-v0 = +-(theta + e w^-1 theta), e = -<theta, w^-1 theta> = 1: one root up to sign, and
    c0 v0 = -v0. <a, v0> = <a, theta> + g(a): the bit just hopped and the bit about to hop, read together."""
    w, c0 = tick.tick_matrix(), E.INVERTER
    th = np.array(e8.THETA, dtype=np.int64)
    wt = np.array(e8.ROOTS[E.WINV_THETA], dtype=np.int64)
    pr = int(E.PROD[E.THETA, E.WINV_THETA])
    assert abs(pr) == 1
    found = set()
    for x in range(-3, 4):
        for y in range(-3, 4):
            v = x * th + y * wt
            if tuple(int(u) for u in v) in e8.INDEX and ((c0 @ v == v).all() or (c0 @ v == -v).all()):
                found.add((x, y))
    assert found == {(1, -pr), (-1, pr)}
    v0 = np.array(e8.ROOTS[E.BOUNDARY], dtype=np.int64)
    assert (v0 == th - pr * wt).all()
    assert all(int(E.PROD[i, E.BOUNDARY]) == int(E.BIT[i]) - pr * int(E.HOP[i]) for i in range(240))
    assert pr == -1 and (E.INVERTER @ v0 == -v0).all()
    assert (w @ wt == th).all()


def test_c_and_the_reversal_on_the_rules() -> None:
    """On the rule: CP's defect is 0 for turning, passing and passing at the boundary (C = -1 central); T's defect is 0
    for turning and passing at the boundary, and 1 for passing: s_theta and s_(w^-1 theta) act on different pairs and
    move a root differently where both act, so every pair on which passing or its reversal acts is passed differently."""
    for r in (True, 'pass', 'pass_both'):
        assert MP.pair_rule_defect(r, 'CP') == 0
    assert MP.pair_rule_defect(True, 'T') == 0 == MP.pair_rule_defect('pass_both', 'T')
    assert MP.pair_rule_defect('pass', 'T') == 1 == MP.pair_rule_defect('pass', 'T', -1)


# ------------------------------------------------------------------------------------------------ guards

def test_the_forced_meetings_are_involutions_that_keep_the_counts() -> None:
    """The meeting done twice gives back what went in (fuse_both and pass_both), and the visible root sum (charge, day
    sum, drift) is kept by it; stepping n ticks and back n returns the raster, stack and all."""
    for rules in BOTH.values():
        for name, make in rules.items():
            p = CPT._forward(make, 9)
            before, r0 = _seen(p), CPT._root_sum(p)
            q = E.copy_raster(p)
            q._meeting(False)
            assert (CPT._root_sum(q) == r0).all(), name
            q._meeting(False)
            assert _seen(q) == before, name
            q.step(N)
            q.unstep(N)
            assert _seen(q) == before, name


def test_the_forced_meetings_do_something() -> None:
    """Something happens: on the passing gas passing at the boundary passes the bit; on the fusing gas chronons fuse
    and split forward in time, and some fusions last a full tick or more."""
    p = _gas('pass_both', 400, 5, MP.BothWaysRaster)()
    passed = 0
    for _ in range(N):
        p.step()
        passed += p.met[0]
    assert passed > 0
    q = _gas('fuse_both', 1500, 3, MP.BothWaysRaster)()
    fused = split = 0
    held = 0
    for _ in range(N):
        q.step()
        fused += q.fused
        split += q.split
        assert q.on is not None
        held = max(held, int((~q.on).sum()))
    assert fused > 0 and split > 0 and held > 0


def test_hydrogen_fusing_both_ways_splits_at_the_next_tick() -> None:
    """The cost of fusing both ways: hydrogen fuses at its first tick, its fused root does not hop on the next (its bit
    is 0), so it is alone on its partner's pixel and splits back; then the two part and do not meet again in 24 ticks.
    On the fusing gas about two thirds of the splits in 60 ticks come one tick after the fusion (620 of 912; two fifths,
    87 of 218, while fusion made only roots of one wave, until run 2853)."""
    h = _hydrogen(MP.BothWaysRaster, 'fuse_both')()
    seen = []
    for _ in range(N):
        h.step()
        seen.append((h.fused, h.split))
    assert seen[:2] == [(1, 0), (0, 1)] and all(x == (0, 0) for x in seen[2:])
    p = _gas('fuse_both', 1500, 3, MP.BothWaysRaster)()
    born: dict[int, int] = {}
    first = total = 0
    for _ in range(60):
        was = np.ones(len(p.root), dtype=bool) if p.on is None else p.on.copy()
        p.step()
        assert p.on is not None
        for j in np.nonzero(was & ~p.on)[0]:
            born[int(j)] = p.t
        for j in np.nonzero(~was & p.on)[0]:
            total += 1
            first += p.t - born.pop(int(j)) == 1
    assert (first, total) == (620, 912)


def test_the_old_rules_are_kept() -> None:
    """raster.BothWaysRaster runs the raster's own rules unchanged ('fuse', 'pass', True, 'light')."""
    for meet, n in (('fuse', 1500), ('pass', 400), (True, 400), ('light', 3000)):
        a, b = _gas(meet, n, 3)(), _gas(meet, n, 3, MP.BothWaysRaster)()
        a.step(N)
        b.step(N)
        assert CPT._seen(a) == CPT._seen(b), meet


def test_the_reversals_are_involutions() -> None:
    """Theta (reverse_both) done twice gives back the raster, for both forced meetings and both signs."""
    for rules in BOTH.values():
        for name, make in rules.items():
            p = CPT._forward(make)
            for sign in (1, -1):
                assert _seen(MP.reverse_both(MP.reverse_both(p, sign), sign)) == _seen(p), (name, sign)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
