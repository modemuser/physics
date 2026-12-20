"""Hidden choices in the raster (run 2722; procedure rules 2 and 21): the guard, and the sign table.

The rule (procedure rule 2, 16 Dec): a choice hidden in code (a table of signs, an ordering, which of a pair comes first) is a
put-in: the mathematics provides it, or it is a Setting until the mathematics does. The guard (rule 21): every table
modem.screen.raster builds at import is a function of the mathematics (E8's roots, the tick, theta, the labels), so it does
not change when E8's 240 roots are listed in another order. Each table is recomputed in a fresh interpreter with
e8.ROOTS relisted (every root in its opposite's place, which keeps each pair's places and reverses its order; and a
random order) and compared, mapped back by the root vectors, with the table of the usual listing.

The established mathematics the sign rests on (Bourbaki, Lie groups ch. VI 1.5-1.7; Humphreys, Reflection groups 1.3-1.8):
a simple system of a root system is a basis with every root a combination of one sign, and W acts simply transitively on
them. For a connected diagram the reflections s_1..s_8 fix the simple roots up to one overall sign: eps_k a_k is a simple
system only if eps_k <a_k, a_l> <= 0 on every edge, so eps is constant. The highest root theta is dominant for exactly one
of the two, so the hop g(alpha) = <w alpha, theta>, which reads theta and not -theta, fixes the positive roots. Their
height ht(alpha) = <alpha, rho>, the sum of the coefficients on the simple roots, is the positive system as a number.

The sign table, before this run (modem.screen.raster._sign_table): _SIGN(a) = sgn Q(a) on the 194 charged roots (Q from the
labels); on the 46 neutral roots (23 pairs) +1 for whichever of a, -a comes first in e8.ROOTS. It is read once: the
meeting 'light' starts a matter chronon with the light -_SIGN(a) u2 hidden.

Run:  PYTHONPATH=src/python python src/python/physics/tests/machine/test_hidden_choices.py
"""
from __future__ import annotations

import ast
import json
import os
import subprocess
import sys
from collections import Counter
from contextlib import contextmanager
from functools import lru_cache
from pathlib import Path
from typing import Any, Callable, Iterator

import numpy as np

from physics.math import e8, kind as P
from physics.modem.screen import raster as E
from physics.modem.stack import signs
from physics.machine import tick
from physics.modem.screen import raster_meetings as MP
from physics.tests.targets import expected_failure, run_module
from physics.observer import dictionary

RASTER_SOURCE = Path(E.__file__)
N = 24                                                     # ticks

# How each table the raster builds at import carries the roots: 'fixed' (no root in it), ('roots', axes, values) with
# the axes that run over the roots and what the entries are ('value' numbers or names, 'root' indices of roots, 'ring'
# indices of rings), 'root' (one root's index), 'reverse' (REVERSE_ROOT: a root map for each sign), 'rings' (the list
# of rings, each a list of roots).
DECLARED: dict[str, Any] = {
    'R': ('roots', (0,), 'value'), 'C': 'fixed', 'TICK_PERM': ('roots', (0,), 'root'),
    'TICK_INV': ('roots', (0,), 'root'), '_G0': ('roots', (0,), 'value'), 'HOP': ('roots', (0,), 'value'),
    'U2': 'fixed', 'SIGMA': ('roots', (0,), 'value'), 'SPACE2': 'fixed', 'LAYOUTS': 'fixed', 'RINGS': 'rings',
    'RING_OF': ('roots', (0,), 'ring'), 'D60': ('roots', (1,), 'value'), '_COL': 'fixed',
    'TICK_POW': ('roots', (1,), 'root'), 'PROD': ('roots', (0, 1), 'value'), 'REFL': ('roots', (0, 1), 'root'),
    'NEG': ('roots', (0,), 'root'), 'THETA': 'root', 'BIT': ('roots', (0,), 'value'), 'U2POS': 'root',
    'U2NEG': 'root', '_SIGN': ('roots', (0,), 'value'), 'PURE': ('roots', (0,), 'value'),
    'CHARGE': ('roots', (0,), 'value'), 'DAYSUM': ('roots', (0,), 'value'),
    'LOOP': 'fixed', 'LOOP_INV': 'fixed', 'THROW': 'fixed', 'TH8': 'fixed', 'INVERTER': 'fixed', 'REVERSE_ROOT': 'reverse',
    '_WINV': 'fixed', 'WINV_THETA': 'root', '_E_BOUNDARY': 'fixed', 'BOUNDARY': 'root',
    'BIT_BOTH': ('roots', (0,), 'value'),
}
NUMBERING = ('RINGS', 'RING_OF')                           # rings numbered and started where e8.orbits meets them

# Run in a fresh interpreter: relist e8.ROOTS in place before anything reads it, build the raster, write every declared
# table in a form keyed by the root vectors. A table read through a root index maps back through e8.ROOTS.
_RELIST = r'''
import json, sys
import numpy as np
from physics.math import e8
mode, declared = sys.argv[1], json.loads(sys.argv[2])
old = list(e8.ROOTS)
if mode == 'swap':
    new = [e8.Root(-x for x in r) for r in old]
elif mode.startswith('random'):
    new = [old[i] for i in np.random.default_rng(int(mode[6:])).permutation(len(old))]
else:
    new = old
e8.ROOTS[:] = new
e8.INDEX.clear()
e8.INDEX.update({r: i for i, r in enumerate(new)})
e8.ROOT_ARRAY[:] = np.array(new, dtype=np.int64)
from physics.modem.screen import raster as E
key = lambda i: ','.join(str(int(v)) for v in e8.ROOTS[int(i)])
ring_key = lambda k: sorted(','.join(str(int(v)) for v in r) for r in E.RINGS[int(k)])
def plain(v):
    return np.asarray(v).tolist() if isinstance(v, np.ndarray) else v
def strict_and_sets(name, kind):
    v = getattr(E, name)
    if kind == 'fixed':
        if isinstance(v, dict):
            return {str(k): plain(x) for k, x in v.items()}, None
        return plain(v), None
    if kind == 'root':
        return key(v), None
    if kind == 'reverse':
        return {str(s): {key(i): key(m[i]) for i in range(len(m))} for s, m in v.items()}, None
    if kind == 'rings':
        strict = [[','.join(str(int(x)) for x in r) for r in ring] for ring in v]
        return strict, sorted(sorted(ring) for ring in strict)
    _, axes, values = kind
    a = np.moveaxis(np.asarray(v, dtype=object), axes, list(range(len(axes))))
    out, sets = {}, {}
    for idx in np.ndindex(*a.shape[:len(axes)]):
        k = '|'.join(key(i) for i in idx)
        x = a[idx]
        if values == 'root':
            x = [key(i) for i in np.ravel(x)] if isinstance(x, np.ndarray) else key(x)
        elif values == 'ring':
            sets[k] = ring_key(x)
        x = x.tolist() if isinstance(x, np.ndarray) else (x.item() if hasattr(x, 'item') else x)
        out[k] = x
    return out, (sets or None)
print(json.dumps({n: strict_and_sets(n, k if isinstance(k, str) else tuple(k)) for n, k in declared.items()}))
'''


def tables_built_at_import() -> list[str]:
    """The names modem.screen.raster assigns at module level in capitals (the tables it builds at import), read from its
    source: the brief's grep, done on the syntax tree."""
    names: list[str] = []
    for node in ast.parse(RASTER_SOURCE.read_text()).body:
        targets = node.targets if isinstance(node, ast.Assign) else [node.target] if isinstance(node, ast.AnnAssign) else []
        for t in targets:
            for n in (t.elts if isinstance(t, ast.Tuple) else [t]):
                if isinstance(n, ast.Name) and n.id.lstrip('_')[:1].isupper() and n.id.lstrip('_') == n.id.lstrip('_').upper():
                    names.append(n.id)
    return names


@lru_cache(maxsize=None)
def relisted(mode: str) -> dict[str, Any]:
    """Every declared table of the raster built with e8.ROOTS listed as `mode` says ('usual', 'swap', 'random<seed>')."""
    env = dict(os.environ, PYTHONPATH=str(Path(e8.__file__).resolve().parents[3]))
    out = subprocess.run([sys.executable, '-c', _RELIST, mode, json.dumps(DECLARED)], capture_output=True, text=True,
                         env=env, check=True)
    return json.loads(out.stdout)


def changed(mode: str, forms: str = 'strict') -> dict[str, int]:
    """The tables that change with the listing, each with how many of its entries change (1 for a table compared
    whole). forms 'sets' compares the rings as sets where the table is a numbering of rings."""
    usual, other = relisted('usual'), relisted(mode)
    out: dict[str, int] = {}
    for name in DECLARED:
        i = 1 if forms == 'sets' and usual[name][1] is not None else 0
        a, b = usual[name][i], other[name][i]
        if a != b:
            out[name] = sum(a[k] != b[k] for k in a) if isinstance(a, dict) and a.keys() == b.keys() else 1
    return out


RELISTINGS = ('swap', 'random7')
NEUTRAL = [i for i, r in enumerate(e8.ROOTS) if P.particle(r).charge == 0]


# ------------------------------------------------------------------------------------------------ the guard

def test_every_table_the_raster_builds_is_declared() -> None:
    """Every capital name modem.screen.raster assigns at module level is declared here with how it carries the roots, so a
    new table is checked against the listing the moment it is written."""
    assert sorted(set(tables_built_at_import())) == sorted(DECLARED), \
        (sorted(set(tables_built_at_import()) - set(DECLARED)), sorted(set(DECLARED) - set(tables_built_at_import())))


def test_the_rasters_tables_are_functions_of_the_math() -> None:
    """Relisting E8's roots (each in its opposite's place; a random order) and building the raster again, every table
    mapped back by the root vectors is the same: the tables are functions of the roots, the tick, theta and the
    labels, not of the order the code lists the roots in. (The rings as sets; their numbering is the next test.)"""
    for mode in RELISTINGS:
        found = changed(mode, 'sets')
        assert not found, (mode, found)


@expected_failure("the rings are numbered, and each is started, where e8.orbits first meets them walking e8.ROOTS "
                  "(23 rings; under the swap the numbering of RING_OF and the order in RINGS change). The rings as sets "
                  "are the math's (the test above). A label of the output (Raster.ring_counts), read by no rule of "
                  "motion; e8.orbits is not this run's file")
def test_target_the_rings_are_numbered_by_the_math() -> None:
    """The target (rule 2): the numbering of the tick's rings does not change with the listing of the roots."""
    for mode in RELISTINGS:
        assert not changed(mode), (mode, changed(mode))


# ------------------------------------------------------------------------------------------------ the sign's source

def test_the_listing_put_the_negative_root_of_each_pair_first() -> None:
    """e8.ROOTS is sorted by the coefficients on the simple roots and a root's coefficients have one sign, so of each
    pair the negative root comes first: index(a) < index(-a)  <=>  ht(a) < 0. The old rule on the neutral roots, +1 for
    the first of the pair, was -sgn ht(a): the positive system's choice, with a minus sign."""
    ht = signs.heights()
    assert all((e8.INDEX[r] < e8.INDEX[-r]) == (ht[i] < 0) for i, r in enumerate(e8.ROOTS))
    assert all(min(r) >= 0 or max(r) <= 0 for r in e8.ROOTS) and list(e8.ROOTS) == sorted(e8.ROOTS)


def test_the_reflections_fix_the_positive_roots_up_to_one_sign_and_theta_fixes_the_sign() -> None:
    """Of the 256 choices of signs eps_k, the simple roots eps_k a_k form a simple system (pairwise <= 0, every root of
    one sign) only for eps = +1 and eps = -1 (the diagram is connected); theta is dominant and positive for eps = +1
    only. So the nine reflections of the tick and the theta the hop reads fix the positive roots, and their height."""
    assert signs.simple_sign_choices() == [(-1,) * 8, (1,) * 8]
    assert [signs.theta_is_dominant(e) for e in signs.simple_sign_choices()] == [False, True]
    assert signs.heights()[e8.INDEX[e8.Root(e8.THETA)]] == 29 == max(signs.heights())


def test_the_sign_table_is_the_charge_then_the_positive_system() -> None:
    """The raster's sign table, from the math: sgn Q(a) where the labels give a charge, -sgn ht(a) on the 46 neutral
    roots (the positive system as the listing had it, so nothing the raster does changes). Odd under a -> -a."""
    ht, q = signs.heights(), [P.particle(r).charge for r in e8.ROOTS]
    want = [int(np.sign(float(q[i]))) if q[i] != 0 else -int(np.sign(ht[i])) for i in range(len(e8.ROOTS))]
    assert E._SIGN.tolist() == want == signs.sign_table().tolist()
    assert bool((E._SIGN[E.NEG] == -E._SIGN).all()) and len(NEUTRAL) == 46


# ------------------------------------------------------------------------------------------------ the candidates

def test_what_tells_a_neutral_root_from_its_opposite() -> None:
    """The 23 neutral pairs: 10 are L and Lbar (the neutral leptons and their conjugates); there the labels' hand, the
    day sum f = -6Y (the tick's own reading, the same on every root of a ring) and sigma = <a, u2> all give one sign,
    +1 on every L. The other 13 (3 gluon pairs, 10 ring pairs) carry one name for a and -a, hand, day sum and sigma 0:
    no label and no reading of the whole day tells them apart. What does: the height (the positive system), which is
    not one sign on the name L (L 34 differs from the other nine), and the first nonzero of the day's bits from tick 0,
    which is defined on every root but changes along the rings (it reads which tick is tick 0) and agrees with -sgn ht
    on 18 of the 46."""
    ht, f = signs.heights(), signs.day_sums()
    names = Counter(dictionary.name(P.particle(e8.ROOTS[i])) for i in NEUTRAL)
    assert names == Counter({'L': 10, 'Lbar': 10, 'gluon': 6, 'ring': 20})
    lep = [i for i in NEUTRAL if dictionary.name(P.particle(e8.ROOTS[i])) in ('L', 'Lbar')]
    rest = [i for i in NEUTRAL if i not in lep]
    for i in lep:
        p = P.particle(e8.ROOTS[i])
        assert np.sign(f[i]) == p.hand == np.sign(E.SIGMA[i]) == (1 if dictionary.name(p) == 'L' else -1)
    assert all(f[i] == 0 == E.SIGMA[i] == P.particle(e8.ROOTS[i]).hand for i in rest)
    assert all(dictionary.name(P.particle(e8.ROOTS[i])) == dictionary.name(P.particle(-e8.ROOTS[i])) for i in rest)
    assert all(f[e8.INDEX[tuple(int(v) for v in E._w @ E.R[i])]] == f[i] for i in range(len(e8.ROOTS)))
    assert Counter(int(np.sign(ht[i])) for i in lep if dictionary.name(P.particle(e8.ROOTS[i])) == 'L') == Counter({1: 9, -1: 1})
    first = signs.first_bit_signs()
    assert 0 not in first.tolist() and bool((first[E.NEG] == -first).all())
    assert not all(len({int(first[e8.INDEX[tuple(r)]]) for r in ring}) == 1 for ring in E.RINGS)
    assert sum(int(first[i]) == -int(np.sign(ht[i])) for i in NEUTRAL) == 18


# ------------------------------------------------------------------------------------------------ the effect

def test_the_sign_is_read_only_where_sigma_is_naught() -> None:
    """The light meeting turns (a; h), (-a; -h) only when |sigma(h)| + |sigma(a)| = 2, the hidden light having
    |sigma| = 2: the matter root has sigma = <a, u2> = 0. So the table is read on the 126 roots with sigma = 0 and on no
    other (on the 114 others the hidden light is set and never shown). Of the 46 neutral roots it is read on 26: the 3
    gluon pairs and the 10 ring pairs, exactly the pairs no label and no day reading tells apart; never on L, Lbar."""
    read = np.nonzero(E.SIGMA == 0)[0]
    assert len(read) == 126
    assert sorted({dictionary.name(P.particle(e8.ROOTS[i])) for i in NEUTRAL if E.SIGMA[i] == 0}) == ['gluon', 'ring']
    assert sum(int(E.SIGMA[i] == 0) for i in NEUTRAL) == 26
    flip = E._SIGN.copy()
    flip[[i for i in NEUTRAL if E.SIGMA[i] != 0]] *= -1                     # L and Lbar flipped: nothing changes
    a, b = _history(_gas, E._SIGN.copy()), _history(_gas, flip)
    assert all((x[2] == y[2]).all() and (x[4] == y[4]).all() for x, y in zip(a, b))


@contextmanager
def sign_table(table: np.ndarray) -> Iterator[None]:
    """The raster run with another sign table (restored after)."""
    old = E._SIGN
    E._SIGN = table.astype(np.int8)
    try:
        yield
    finally:
        E._SIGN = old


def _odd_tables() -> dict[str, np.ndarray]:
    flip = E._SIGN.copy()
    flip[NEUTRAL] *= -1
    return {'the raster\'s': E._SIGN.copy(), 'neutral pairs flipped': flip, 'all flipped': -E._SIGN}


def _gas() -> MP.Raster:
    """1500 pairs a, -a each on one pixel, and 3000 chronons at random, meet = 'light'"""
    p = MP.Raster(32, 'ii')
    p.meet = 'light'
    rng = np.random.default_rng(5)
    pix, r = rng.integers(0, 32, (1500, 2)), rng.integers(0, 240, 1500)
    p.add(np.vstack([pix, pix]), np.concatenate([r, E.NEG[r]]))
    p.add(rng.integers(0, 32, (3000, 2)), rng.integers(0, 240, 3000))
    return p


def _neutral_pair() -> MP.Raster:
    """a neutral gluon root and its opposite on one pixel, meet = 'light' (they annihilate at once)"""
    p = MP.Raster(32, 'ii')
    p.meet = 'light'
    a = E.roots_of('gluon')[0]
    p.add([(16, 16), (16, 16)], [a, int(E.NEG[a])])
    return p


def _history(make: Callable[[], MP.Raster], table: np.ndarray, n: int = N) -> list[tuple[Any, ...]]:
    with sign_table(table):
        p, out = make(), []
        for _ in range(n):
            p.step()
            assert p.hid is not None
            out.append((p.t, p.pixels().copy(), p.root.copy(), p.hid.copy(), p.c.copy()))
    return out


def test_the_rasters_picture_does_not_see_the_choice() -> None:
    """For any odd sign table the light raster shows the same: at every tick the same chronons on the same pixels with
    the same roots, (pixel, shown root) as a count, and the hidden roots the same up to Psi, which negates the hidden
    root of a chronon whose matter root (shown, or hidden under its light) the two tables sign differently. The
    annihilation (a; h), (-a; -h) -> (h; a), (-h; -a) and its reverse commute with Psi as counts on one pixel."""
    base = _odd_tables()['the raster\'s']
    ref = _history(_gas, base)
    assert sum(int(abs(E.SIGMA[x]) == 2) for x in ref[-1][2]) > sum(int(abs(E.SIGMA[x]) == 2) for x in _gas().root)
    for name, table in _odd_tables().items():
        differ = table != base
        for (t, pix, root, hid, _), (_, pix2, root2, hid2, _) in zip(ref, _history(_gas, table)):
            r0 = E.at_tick_zero_arr(root, t)
            matter = np.where(np.abs(E.SIGMA[r0]) == 2, hid, r0)
            psi = np.where(differ[matter] & (np.abs(E.SIGMA[matter]) != 2), E.NEG[hid], hid)
            seen = Counter(zip(map(tuple, pix.tolist()), root.tolist(), psi.tolist()))
            assert seen == Counter(zip(map(tuple, pix2.tolist()), root2.tolist(), hid2.tolist())), (name, t)


def test_the_choice_is_seen_only_in_the_link_places_of_the_two_that_meet() -> None:
    """Which of the two on a pixel takes which light is what the table decides. It shows only where the two came to
    the pixel by different places on the four links (the raster is the links' image under a layout): for a pair started
    on one pixel the places with their roots are the same as a count; on the gas they are not."""
    base, flip = _odd_tables()['the raster\'s'], _odd_tables()['neutral pairs flipped']

    def places(h: list[tuple[Any, ...]]) -> list[Counter[Any]]:
        return [Counter(zip(map(tuple, c.tolist()), root.tolist())) for _, _, root, _, c in h]
    a, b = _history(_neutral_pair, base), _history(_neutral_pair, flip)
    assert places(a) == places(b) and [x[2].tolist() for x in a] != [x[2].tolist() for x in b]
    assert places(_history(_gas, base)) != places(_history(_gas, flip))


# ------------------------------------------------------------------------------------------------ CP

def _cp_from_the_start(make: Callable[[], MP.Raster], table: np.ndarray) -> bool:
    """CP(step^n S) == step^n CP(S), S taken before its first meeting, so the start's hidden lights come from the
    table on both sides."""
    with sign_table(table):
        p = make()
        q = E.copy_raster(p)
        q.step(N)
        x = MP.conjugate(E.invert(p))
        x.step(N)
        y = MP.conjugate(E.invert(q))
        return (x.pixels().tolist(), x.root.tolist(), x.hid.tolist()) == (y.pixels().tolist(), y.root.tolist(), y.hid.tolist())


def test_an_odd_sign_table_keeps_cp() -> None:
    """With either choice on the neutral pairs (and with every sign flipped) CP holds from the start, chronon by
    chronon: the table is odd, so hidden(-a) = -hidden(a) and C carries the start to the start; P touches no root. The
    sign table cannot break CP as the light reads it."""
    for name, table in _odd_tables().items():
        for make in (_gas, _neutral_pair):
            assert _cp_from_the_start(make, table), name


def test_a_sign_table_breaks_c_exactly_where_it_is_not_odd() -> None:
    """A table even on the neutral pairs (+1 on both of each) breaks CP on the gas: a and -a hide the same light, C
    carries a's start to one the table does not give -a. So what keeps CP is the table's oddness: an odd table tells
    a from -a and still commutes with C (as the hop does, g(-a) = -g(a)); a CP-odd rule needs a table read unevenly,
    not a table that tells a from -a (run 2719's sentence corrected)."""
    even = E._SIGN.copy()
    even[NEUTRAL] = 1
    assert not _cp_from_the_start(_gas, even)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
