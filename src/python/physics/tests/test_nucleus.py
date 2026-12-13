"""The formula of nucleus.py against the measured table (IAEA ground states).   Run:  .venv/bin/python src/python/physics/tests/test_nucleus.py

Each test is an experiment with a number in it. Three kinds:
  holds       what the formula gets right today; the bound is a floor, so a change that makes it worse fails.
  sharp       a number of the formula checked against its neighbours (30 against 29 and 31, and so on).
  known gap   what the formula gets wrong today, written as a test that the gap is still there.
              When one of these fails, something got better: move it up to 'holds'.
Only measured bindings are used; the evaluators' estimates in the file (column me_systematics) are left out.
"""
from __future__ import annotations

import csv
import os
import sys
from collections.abc import Callable
from typing import Any

import numpy as np
from numpy.typing import NDArray

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
DATA = os.path.join(ROOT, 'registry', 'data')
from physics.matter import nucleus as nu


def load() -> dict[tuple[int, int], float]:
    """{(Z, N): measured binding in MeV}. The file gives keV a nucleon; taken to 1 keV a nucleon, as the page does."""
    out: dict[tuple[int, int], float] = {}
    with open(os.path.join(DATA, 'iaea_ground_states.csv')) as f_in:
        for r in csv.DictReader(f_in):
            try:
                Z, N = int(r['z']), int(r['n'])
            except ValueError:
                continue
            if Z < 2 or N < 2 or not r['binding'].strip() or r['me_systematics'].strip() == 'Y':
                continue
            out[(Z, N)] = round(float(r['binding']) / 1000, 3) * (Z + N)
    return out


M: dict[tuple[int, int], float] = load()
MISS: dict[tuple[int, int], float] = {k: nu.binding(*k) - M[k] for k in M}          # formula - measured, MeV: + means the formula holds too much


def _all_sel(_Z: int, _N: int) -> bool:
    return True


def mean_miss(sel: Callable[[int, int], bool] = _all_sel) -> float:
    return float(np.mean([abs(v) for k, v in MISS.items() if sel(*k)]))


def _default_sel(Z: int, N: int) -> bool:
    return Z + N >= 16 and Z >= 8 and N >= 8


def refit(
    build: Callable[[int, int], tuple[float, float, float]],
    sel: Callable[[int, int], bool] = _default_sel,
) -> tuple[float, NDArray[np.float64]]:       # the 2457 nuclides the two numbers were read from
    """Least squares for PAIR and UNIT with the formula changed by build(Z, N) -> (fixed, pair column, count column)."""
    ks = [k for k in M if sel(*k)]
    rows = [build(*k) for k in ks]
    fixed = np.array([r[0] for r in rows], dtype=np.float64)
    X = np.array([r[1:] for r in rows], dtype=np.float64)
    y = np.array([M[k] for k in ks], dtype=np.float64)
    lstsq_fn: Any = np.linalg.lstsq
    c: NDArray[np.float64] = lstsq_fn(X, y - fixed, rcond=None)[0]
    return float(np.mean(np.abs(fixed + X @ c - y))), c


def columns(Z: int, N: int, left_out: float = 1.0, bit: float = nu.bit(), push: float = 1.0, layer: float = nu.LAYER) -> tuple[float, float, float]:
    u = (Z + N) / 4
    def c_fn(z: int, n: int) -> float:
        return push * nu.push(z, n) + layer * (nu.layers(z, n) + nu.inner(z, n)) + nu.odd(z, n)
    return u * nu._chart("helium4_binding") - bit * nu.kind_bits(Z, N), nu.pairs(u) - left_out, -(c_fn(Z, N) - u * c_fn(2, 2))


def drop(B: Callable[[int, int], float], kind: str, a: int, other: int) -> float:
    """How much less the two nucleons after a closure are worth than the two before it."""
    def f(n: int) -> float:
        return B(n, other) if kind == 'p' else B(other, n)
    return (f(a) - f(a - 2)) - (f(a + 2) - f(a))


def mean_drop(kind: str, a: int) -> tuple[float, float, int]:
    meas: list[float] = []
    form: list[float] = []
    def _m(z: int, n: int) -> float:
        return M[(z, n)]
    for other in range(2, 180, 2):
        need = [(a + d, other) if kind == 'p' else (other, a + d) for d in (-2, 0, 2)]
        if all(k in M for k in need):
            meas.append(drop(_m, kind, a, other))
            form.append(drop(nu.binding, kind, a, other))
    return float(np.mean(meas)), float(np.mean(form)), len(meas)


# ------------------------------------------------------------------------------------------------ holds

def test_helium_4_is_exact():
    assert abs(MISS[(2, 2)]) < 1e-9


def test_whole_table_mean_miss():
    assert len(M) == 2540
    assert mean_miss() < 1.85, mean_miss()                                 # 1.84 MeV over 2540 measured nuclides


def test_miss_by_size():
    bounds = {(16, 39): 3.1, (40, 99): 2.31, (100, 208): 1.6, (209, 300): 2.3}      # MeV a nucleus: 2.96, 2.21, 1.37, 2.23.
    # With the bit of kind at 20 ln 2 deuterons (8 Dec) the heaviest are held too much: 209 and up was under 1.8 with 30 counts a bit.
    for (lo, hi), b in bounds.items():
        m = mean_miss(lambda Z, N, l=lo, h=hi: l <= Z + N <= h)
        assert m < b, (lo, hi, m)


def test_per_nucleon_above_100():
    m = float(np.mean([abs(v) / (k[0] + k[1]) for k, v in MISS.items() if k[0] + k[1] >= 100]))
    assert m < 0.011, m                                                    # one part in 800 of 8 MeV a nucleon


def test_some_nuclei_by_name():
    for name, Z, N, within in (('calcium-40', 20, 20, 1.5), ('lead-208', 82, 126, 1.0), ('uranium-238', 92, 146, 2.6), ('iron-56', 26, 30, 3.0)):
        assert abs(MISS[(Z, N)]) < within, (name, MISS[(Z, N)])


def test_most_stable_nuclide_of_each_size():
    """On each line of fixed size, the nuclide of least mass (binding + 0.782 MeV a proton) is the formula's, within one."""
    hit = tot = 0
    for A in range(16, 270):
        zs = [Z for (Z, N) in M if Z + N == A]
        if len(zs) < 3:
            continue
        zm = max(zs, key=lambda Z: M[(Z, A - Z)] + 0.782 * Z)
        zf = max(zs, key=lambda Z: nu.binding(Z, A - Z) + 0.782 * Z)
        tot += 1
        hit += abs(zm - zf) <= 1
    assert hit >= VALLEY_FLOOR, (hit, tot)


def test_parity_needs_nothing_more():
    for pz, pn in ((0, 0), (0, 1), (1, 0), (1, 1)):
        m = float(np.mean([v for k, v in MISS.items() if k[0] % 2 == pz and k[1] % 2 == pn and k[0] + k[1] >= 16]))
        assert abs(m) < 0.4, (pz, pn, m)


def test_no_nucleon_held_at_a_loss():
    """The rule closes what was the largest gap: the very neutron-rich light nuclei (boron-21 was -27.7, helium-10 -29.2)."""
    for name, Z, N, within in (('boron-21', 5, 16, 2.0), ('helium-10', 2, 8, 2.0), ('boron-19', 5, 14, 3.0), ('carbon-22', 6, 16, 7.0)):
        assert abs(MISS[(Z, N)]) < within, (name, MISS[(Z, N)])
    assert mean_miss(lambda Z, N: Z + N < 16) < 1.7, mean_miss(lambda Z, N: Z + N < 16)      # 1.63; was 4.67
    raw = float(np.mean([abs(nu.payout_less_cost(*k) - M[k]) for k in M]))
    assert mean_miss() < raw - 0.1, (mean_miss(), raw)                                        # 1.84 against 1.99


def test_last_neutron_pays_or_not():
    """Where the formula says a neutron pays, the measured one pays: the other way round only at helium-5 (by 0.02 MeV, since 8 Dec)."""
    wrong = both = 0
    for (Z, N) in M:
        if (Z, N - 1) in M:
            meas = M[(Z, N)] - M[(Z, N - 1)] > 0
            form = nu.payout_less_cost(Z, N) - nu.payout_less_cost(Z, N - 1) > 0
            wrong += form and not meas
            both += form == meas
    assert wrong <= 1 and both >= 2357, (wrong, both)


# ------------------------------------------------------------------------------------------------ holds: the ways out
# A way out releases energy when what is left is held by more than what was there. n -> p gives 0.782 MeV (neutron less hydrogen).
# Nucleons leaving are judged on payout_less_cost (the rule in binding already acts on them); beta and helium-4 on binding.

NH = 0.782
WAYS = {
    'neutron out': ((0, -1), 0.0, nu.payout_less_cost), 'proton out': ((-1, 0), 0.0, nu.payout_less_cost),
    'two neutrons out': ((0, -2), 0.0, nu.payout_less_cost), 'two protons out': ((-2, 0), 0.0, nu.payout_less_cost),
    'beta minus': ((1, -1), NH, nu.binding), 'beta plus or capture': ((-1, 1), -NH, nu.binding),
    'helium-4 out': ((-2, -2), nu._chart("helium4_binding"), nu.binding),
}


def released(way: str, Z: int, N: int, B: Callable[[int, int], float] | None = None) -> float:
    (dz, dn), add, formula = WAYS[way]
    B_fn = B or formula
    return B_fn(Z + dz, N + dn) + add - B_fn(Z, N)


def yes_no(way: str) -> tuple[float, float, int]:
    (dz, dn), _, _ = WAYS[way]
    ks = [k for k in M if (k[0] + dz, k[1] + dn) in M]
    def _m(z: int, n: int) -> float:
        return M[(z, n)]
    meas = np.array([released(way, *k, B=_m) for k in ks], dtype=np.float64)
    form = np.array([released(way, *k) for k in ks], dtype=np.float64)
    return float(((meas > 0) == (form > 0)).mean()), float(np.abs(form - meas).mean()), len(ks)


def measured_ways() -> dict[tuple[int, int], tuple[str, bool]]:
    """{(Z, N): (first decay mode, 'STABLE' or not)} for the measured nuclides."""
    out: dict[tuple[int, int], tuple[str, bool]] = {}
    with open(os.path.join(DATA, 'iaea_ground_states.csv')) as f_in:
        for r in csv.DictReader(f_in):
            try:
                k = (int(r['z']), int(r['n']))
            except ValueError:
                continue
            if k in M:
                out[k] = (r['decay_1'].strip(), r['half_life'].strip() == 'STABLE')
    return out


MODES = measured_ways()


def test_every_way_out_yes_or_no():
    """Does the way out release energy? Share of nuclides where formula and measurement agree, and the energy's mean miss."""
    floors = {'neutron out': (0.988, 0.60), 'proton out': (0.984, 0.67), 'two neutrons out': (0.987, 0.90),
              'two protons out': (0.991, 1.10), 'beta minus': (0.958, 0.80), 'beta plus or capture': (0.958, 0.80),   # 0.959 before the inner seats of 9 Dec
             
              'helium-4 out': (0.964, 1.00)}       # 98.9 %, 0.57 MeV | 98.5, 0.64 | 98.8, 0.86 | 99.2, 1.07 | 96.0, 0.77 | 96.0, 0.77 | 96.5, 0.95
    for way, (share, mev) in floors.items():
        got = yes_no(way)
        assert got[0] >= share and got[1] <= mev, (way, got)


def test_the_measured_way_out_releases_energy():
    need = {'B-': ('beta minus', 883), 'EC+B+': ('beta plus or capture', 810), 'A': ('helium-4 out', 356), 'N': ('neutron out', 14),
            '2P': ('two protons out', 6)}                                  # of 931, 810, 356, 15, 6 (beta minus 887, neutron out 15 before 8 Dec)
    for mode, (way, floor) in need.items():
        (dz, dn), _, _ = WAYS[way]
        hit = sum(1 for k, v in MODES.items() if v[0] == mode and k[0] + dz >= 2 and k[1] + dn >= 2 and released(way, *k) > 0)
        assert hit >= floor, (mode, hit)


def test_direction_of_beta_decay():
    hit = tot = 0
    for k, (mode, _) in MODES.items():
        if mode in ('B-', 'EC+B+', 'EC', 'B+'):
            minus = released('beta minus', *k) > (released('beta plus or capture', *k) if k[0] > 2 else -99)
            tot += 1
            hit += minus == (mode == 'B-')
    assert hit >= 1838, (hit, tot)                                         # of 1863 (1843 before 8 Dec, 1841 before the inner seats of 9 Dec)


def test_stable_nuclides_have_no_beta_way_out():
    st = [k for k, v in MODES.items() if v[1]]
    ok = sum(1 for k in st if released('beta minus', *k) <= 0 and (k[0] <= 2 or released('beta plus or capture', *k) <= 0))
    assert ok >= 205, (ok, len(st))                                        # of 241 (207 before 8 Dec, 206 before 9 Dec)


def test_helium_4_does_not_belong_in_the_binding_rule():
    """A helium-4 that would gain by leaving is still held for a while (it has the push to cross): the nucleus keeps its binding.

    Put into the rule beside the nucleons, the mean miss goes from 1.84 to 10.8 MeV.
    """
    E: dict[tuple[int, int], float] = {}

    def held(Z: int, N: int) -> float:
        todo: list[tuple[int, int]] = [(Z, N)]
        while todo:
            z, n = todo[-1]
            if (z, n) in E:
                todo.pop()
                continue
            below = [(k, add) for k, add in (((z - 1, n), 0.0), ((z, n - 1), 0.0), ((z - 2, n - 2), nu._chart("helium4_binding"))) if k[0] >= 2 and k[1] >= 2]
            missing = [k for k, _ in below if k not in E]
            if missing:
                todo.extend(missing)
                continue
            E[(z, n)] = max([nu.payout_less_cost(z, n)] + [E[k] + add for k, add in below])
            todo.pop()
        return E[(Z, N)]
    with_helium = float(np.mean([abs(held(*k) - M[k]) for k in M]))
    assert with_helium > 5 * mean_miss(), (with_helium, mean_miss())


# ------------------------------------------------------------------------------------------------ sharp

def test_bit_of_kind_is_twenty_ln_2_deuterons():
    """The worth of a bit is not fitted: 20 ln 2 x 2.224 = 30.83 MeV. Three per cent either way is clearly worse."""
    assert abs(nu.bit() - 30.831) < 0.001, nu.bit()
    at = {w: refit(lambda Z, N, ww=w: columns(Z, N, bit=ww * nu.bit()))[0] for w in (0.97, 1.0, 1.03)}
    assert at[1.0] < at[0.97] - 0.4 and at[1.0] < at[1.03] - 0.05, at      # 2.26, 1.84, 1.92: the table would take 31.07 MeV (1.78)


def test_push_against_layers_and_odd_is_loose():
    """Until 8 Dec this was test_push_1_is_sharp (2.62, 1.81, 2.79): sharp against the 30 counts a bit of kind. With the bit in MeV
    the push's weight is the fitted UNIT, and its ratio to layers and odd hardly matters; the sharp number is now the bit's worth."""
    at = {w: refit(lambda Z, N, ww=w: columns(Z, N, push=ww))[0] for w in (0.95, 1.0, 1.05)}
    assert max(at.values()) - min(at.values()) < 0.02, at                  # 1.842, 1.836, 1.837


def test_leaving_one_pair_out_beats_counting_all():
    at = {k: refit(lambda Z, N, kk=k: columns(Z, N, left_out=kk))[0] for k in (0, 1, 3)}
    assert at[1] < at[0] - 0.4 and at[1] < at[3] - 0.4, at                 # 2.41, 1.81, 2.45


def test_the_fitted_numbers_are_the_fit():
    _miss, (pair, unit) = refit(columns)
    assert abs(pair - nu._chart("chart_pair")) < 0.002 and abs(unit - nu._chart("chart_count")) < 0.001, (pair, unit)


# ------------------------------------------------------------------------------------------------ known gaps

def test_gap_valley_too_steep():
    """Six or more protons from the most stable, the formula holds too little; in the middle a little too much."""
    far: list[float] = []
    mid: list[float] = []
    for (Z, N), v in MISS.items():
        A = Z + N
        if A < 40:
            continue
        zs = [z for (z, _n) in M if z + _n == A]
        zm = max(zs, key=lambda z: M[(z, A - z)] + 0.782 * z)
        if abs(Z - zm) >= 6:
            far.append(v)
        elif abs(Z - zm) <= 1:
            mid.append(v)
    assert float(np.mean(far)) < -1.5 and float(np.mean(mid)) > 0.4, (np.mean(far), np.mean(mid))




def test_gap_closures_too_weak_when_large_too_strong_when_small() -> None:
    for kind, a in (('n', 50), ('n', 82), ('p', 50), ('p', 28)):
        meas, form, _n = mean_drop(kind, a)
        assert form < meas - 0.4, (kind, a, meas, form)                    # e.g. 82 neutrons: 4.5 measured, 2.5
    for kind, a in (('p', 14),):    # with no nucleon held at a loss: 8 neutrons 9.0 against 8.3 (was 10.8), 8 protons 10.4 against 12.2 (was 14.4)
        meas, form, _n = mean_drop(kind, a)
        assert form > meas + 1.0, (kind, a, meas, form)                    # 14 protons: 7.9 measured


def test_gap_cusp_at_N_equals_Z():
    on = np.mean([v for k, v in MISS.items() if k[0] == k[1] and k[0] + k[1] >= 16])
    beside = np.mean([v for k, v in MISS.items() if abs(k[0] - k[1]) == 1 and k[0] + k[1] >= 16])
    assert beside - on > 0.7, (on, beside)                                 # N = Z is held about 1 MeV more than its neighbours


def test_gap_slow_wave_with_size() -> None:
    def s(lo: int, hi: int) -> float:
        return float(np.mean([v for k, v in MISS.items() if lo <= k[0] + k[1] < hi]))
    assert s(40, 90) > 0.8 and s(130, 170) < -1.0, (s(40, 90), s(130, 170))   # 0.96, -1.50 since the inner seats of 9 Dec (the light end was 1.7 below 60)


def test_gap_count_across_the_valley_is_lower() -> None:
    """Read on lines of fixed size alone, the count's worth is 0.92 MeV, not the 1.033 of the whole fit; kind over push stays 30."""
    by: dict[int, list[tuple[int, int]]] = {}
    for k in M:
        if k[0] + k[1] >= 16:
            by.setdefault(k[0] + k[1], []).append(k)
    ks = [k for v in by.values() if len(v) >= 5 for k in v]
    size = np.array([k[0] + k[1] for k in ks], dtype=np.int64)

    def centred(f: Callable[[int, int], float]) -> NDArray[np.float64]:
        v = np.array([f(*k) for k in ks], dtype=float)
        for a in set(int(x) for x in size.tolist()):
            v[size == a] -= v[size == a].mean()
        return v

    c_push = centred(lambda Z, N: -nu.push(Z, N))
    c_kind = centred(lambda Z, N: -nu.kind_bits(Z, N))
    c_lay = centred(lambda Z, N: -nu.layers(Z, N))
    c_odd = centred(lambda Z, N: -nu.odd(Z, N))
    X = np.empty((len(ks), 4), dtype=np.float64)
    X[:, 0], X[:, 1], X[:, 2], X[:, 3] = c_push, c_kind, c_lay, c_odd
    lstsq_fn: Any = np.linalg.lstsq
    c: NDArray[np.float64] = lstsq_fn(X, centred(lambda Z, N: M[(Z, N)]), rcond=None)[0]
    assert 29 < float(c[1] / c[0]) < 30.5, float(c[1] / c[0])                # 29.7
    assert 0.90 < float(c[0]) < 0.94, float(c[0])                            # 0.920, against UNIT = 1.033


VALLEY_FLOOR = 223      # of 244 sizes (228 with 30 counts a bit of kind, before 8 Dec; 226 before the inner seats of 9 Dec)

if __name__ == '__main__':
    tests = [(n, f) for n, f in sorted(globals().items()) if n.startswith('test_') and callable(f)]
    bad = 0
    for n, f in tests:
        try:
            f()
            print('ok   ', n)
        except AssertionError as e:
            bad += 1
            print('FAIL ', n, e)
    print(f'{len(tests) - bad} of {len(tests)} pass; mean miss {mean_miss():.2f} MeV over {len(M)} measured nuclides')
    sys.exit(1 if bad else 0)
