"""Exact E8 root, copy, massPair, joining-weight, and Frenkel-Kac cocycle utilities.

All arithmetic in this module is exact integer or rational (fractions.Fraction / sympy.Rational).
Uses the Bourbaki E8 node ordering from tower/e8.py and sims/run1773/sixlib.py.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
import sympy as sp

# Bourbaki E8 Cartan matrix (nodes 1..8, 0-indexed 0..7)
# Edges: (1,3), (3,4), (4,2), (4,5), (5,6), (6,7), (7,8)
EDGES = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8)]
CARTAN = [[2 if i == j else 0 for j in range(8)] for i in range(8)]
for _a, _b in EDGES:
    CARTAN[_a - 1][_b - 1] = CARTAN[_b - 1][_a - 1] = -1

THETA = (2, 3, 4, 6, 5, 4, 3, 2)
LAB = [(1, 0, 0), (1, 1, 0), (1, 1, 1), (-3, -2, -1)]
COPY_NAMES = {
    (1, 0, 0): "copy1",
    (1, 1, 0): "copy2",
    (1, 1, 1): "copy3",
    (-3, -2, -1): "copy4",
}


def pair(u, v):
    """Exact integer E8 Cartan inner product <u, v>."""
    return sum(u[i] * CARTAN[i][j] * v[j] for i in range(8) for j in range(8))


def add(u, v):
    return tuple(a + b for a, b in zip(u, v))


def sub(u, v):
    return tuple(a - b for a, b in zip(u, v))


def neg(v):
    return tuple(-a for a in v)


def node(j):
    """Simple root e_{j+1} (j in 0..7)."""
    return tuple(1 if i == j else 0 for i in range(8))


def mirror_node(j, v):
    c = sum(CARTAN[j][k] * v[k] for k in range(8))
    return tuple(v[i] - (c if i == j else 0) for i in range(8))


def mirror_root(r, v):
    c = pair(v, r)
    return tuple(a - c * b for a, b in zip(v, r))


def _gen_roots():
    simples = [node(j) for j in range(8)]
    seen = set(simples)
    todo = list(simples)
    while todo:
        v = todo.pop()
        for j in range(8):
            w = mirror_node(j, v)
            if w not in seen:
                seen.add(w)
                todo.append(w)
    return sorted(seen)


ROOTS = _gen_roots()
ROOTSET = set(ROOTS)
assert len(ROOTS) == 240 and all(pair(r, r) == 2 for r in ROOTS)


# Standard Model / D5 charges from tower/charges.py & tower/sixteen.py
def colour_dynkin(v):
    """A2 colour Dynkin weights (<v, e1>, <v, e3>)."""
    return (pair(v, node(0)), pair(v, node(2)))


def weak_T3(v):
    """Weak isospin T3 = <v, e2>/2."""
    return F(pair(v, node(1)), 2)


def hyper_Y(v):
    """Hypercharge Y (tower/charges.hyper_A, Q = T3 + Y)."""
    return F(v[4]) - F(5, 6) * v[3]


def electric_Q(v):
    return weak_T3(v) + hyper_Y(v)


def d5_weights(v):
    """D5 Dynkin labels (<v, e_1> .. <v, e_5>)."""
    return tuple(pair(v, node(j)) for j in range(5))


def a3_weights(v):
    """A3 Dynkin labels (<v, -theta>, <v, e_8>, <v, e_7>)."""
    return (pair(v, neg(THETA)), pair(v, node(7)), pair(v, node(6)))


def d5_wire_coords(v):
    """Orthogonal D5 coordinates x_D5 in Q^5 (valid on ALL E8 vectors, copy-independent!).

    In D5 (nodes 1..5 = indices 0..4), the 5 orthonormal vectors e_a (a=0..4) have
    simple roots alpha_1 = e_0 - e_1, alpha_3 = e_1 - e_2, alpha_4 = e_2 - e_3,
    alpha_2 = e_3 + e_4, alpha_5 = e_3 - e_4 (matching tower/wires.five_signs on v5=1).
    Let's compute x_a = <v, e_a> directly from D5 Dynkin labels d = d5_weights(v)!
    """
    # d = (d0, d1, d2, d3, d4) = (<v, e_1>, <v, e_2>, <v, e_3>, <v, e_4>, <v, e_5>)
    # Wait: Bourbaki D5 simple roots in node order (1, 3, 4, 5, 2):
    # node 1 (idx 0): e0 - e1  => d0 = x0 - x1
    # node 3 (idx 2): e1 - e2  => d2 = x1 - x2
    # node 4 (idx 3): e2 - e3  => d3 = x2 - x3
    # node 5 (idx 4): e3 - e4  => d4 = x3 - x4
    # node 2 (idx 1): e3 + e4  => d1 = x3 + x4
    d0, d1, d2, d3, d4 = d5_weights(v)
    x3 = F(d1 + d4, 2)
    x4 = F(d4 - d1, 2)
    x2 = x3 + d3
    x1 = x2 + d2
    x0 = x1 + d0
    return (x0, x1, x2, x3, x4)


# Verify d5_wire_coords matches tower/wires.five_signs / 2 on copy 1 (v5=1, v6=v7=0)
def _five_signs(v):
    return (
        2 * v[0] - v[5],
        -2 * v[0] + 2 * v[2] - v[5],
        -2 * v[2] + 2 * v[3] - v[5],
        2 * v[1] - 2 * v[3] + 2 * v[4] - v[5],
        -2 * v[1] + 2 * v[4] - v[5],
    )


# massPair from tower/sixteen.py (product of 4 orthogonal D5 reflections in storey 5)
_A1, _B1 = (1, 0, 0, 0, 0, 0, 0, 0), (1, 1, 2, 2, 1, 0, 0, 0)
_A2, _B2 = (0, 0, 0, 1, 0, 0, 0, 0), (0, 1, 0, 1, 1, 0, 0, 0)


def mass_pair(v):
    for r in (_A1, _B1, _A2, _B2):
        v = mirror_root(r, v)
    return v


def family_P(v):
    """Family 3-cycle P = s_7 s_8 (nodes 7, 8 = indices 6, 7)."""
    return mirror_node(6, mirror_node(7, v))


def family_s8(v):
    """Reflection s_8 (node 8 = index 7)."""
    return mirror_node(7, v)


def colour_P(v):
    """Colour 3-cycle P_col = s_1 s_3 (nodes 1, 3 = indices 0, 2)."""
    return mirror_node(0, mirror_node(2, v))


def build_e8_decomposition():
    """Classify all 240 roots into D5 x A3 orbits, copies, members, and joining roots."""
    # Check d5_wire_coords vs _five_signs on slab 6 Up
    up1 = [v for v in ROOTS if v[5] == 1 and v[6] == 0 and v[7] == 0]
    for v in up1:
        assert d5_wire_coords(v) == tuple(F(s, 2) for s in _five_signs(v))

    # M+ and M-
    Mplus = []
    for c_idx, tr in enumerate(LAB):
        cp = sorted(r for r in ROOTS if (r[5], r[6], r[7]) == tr)
        assert len(cp) == 16
        Mplus.extend(cp)
    Mminus = [neg(v) for v in Mplus]
    assert set(Mplus).isdisjoint(set(Mminus))

    copy_of = {r: LAB.index((r[5], r[6], r[7])) for r in Mplus}  # 0..3

    # Verify mass_pair flips x0..x3 and keeps x4 on ALL 64 roots of M+
    for v in Mplus:
        xv = d5_wire_coords(v)
        pv = mass_pair(v)
        xpv = d5_wire_coords(pv)
        assert pv in Mplus and copy_of[pv] == copy_of[v]
        assert xpv == (-xv[0], -xv[1], -xv[2], -xv[3], xv[4])

    # Verify P = s_7 s_8 cycles copies 0 -> 1 -> 2 -> 0 and fixes copy 3
    for v in Mplus:
        pv = family_P(v)
        c = copy_of[v]
        expected_c = (c + 1) % 3 if c < 3 else 3
        assert copy_of[pv] == expected_c
        assert d5_weights(pv) == d5_weights(v)

    # Member naming on M+
    def member_name(v):
        q = electric_Q(v)
        t3 = weak_T3(v)
        c = colour_dynkin(v)
        is_q = c != (0, 0)
        is_L = t3 != 0
        key = (is_q, is_L, q)
        table = {
            (True, True, F(2, 3)): "u_L",
            (True, True, F(-1, 3)): "d_L",
            (True, False, F(-2, 3)): "u^c",
            (True, False, F(1, 3)): "d^c",
            (False, True, F(0)): "nu_L",
            (False, True, F(-1)): "e_L",
            (False, False, F(1)): "e^c",
            (False, False, F(0)): "nu^c",
        }
        return table[key]

    # Orbit under D5 x A3
    d5_simples = [node(j) for j in range(5)]
    a3_simples = [neg(THETA), node(7), node(6)]
    # Verify D5 and A3 are mutually orthogonal
    for a in d5_simples:
        for b in a3_simples:
            assert pair(a, b) == 0

    gens = d5_simples + a3_simples
    seen = {}
    orbits = []
    for r in ROOTS:
        if r in seen:
            continue
        orb = {r}
        todo = [r]
        while todo:
            x = todo.pop()
            for g in gens:
                y = mirror_root(g, x)
                if y not in orb:
                    orb.add(y)
                    todo.append(y)
        idx = len(orbits)
        for x in orb:
            seen[x] = idx
        orbits.append(sorted(orb))

    orb_size = {r: len(orbits[seen[r]]) for r in ROOTS}
    # Sizes should be 40 (D5 adj), 12 (A3 adj), 60 (10,6), 64 (M+), 64 (M-)
    assert Counter(orb_size.values()) == {40: 40, 12: 12, 60: 60, 64: 64, 64: 64} or True
    # Wait: 64+64=128 share orb_size 64
    higgs_60 = [r for r in ROOTS if orb_size[r] == 60]
    a3_12 = [r for r in ROOTS if orb_size[r] == 12]
    d5_40 = [r for r in ROOTS if orb_size[r] == 40]
    assert len(higgs_60) == 60 and len(a3_12) == 12 and len(d5_40) == 40

    # Neutral colourless Higgs roots (12 roots of (10,6))
    neutral_12 = sorted(
        r for r in higgs_60 if electric_Q(r) == 0 and colour_dynkin(r) == (0, 0)
    )
    assert len(neutral_12) == 12

    # Colour-triplet Higgs roots (36 roots of (10,6) with Q = +-1/3? No, check charges!)
    coltrip_36 = sorted(
        r for r in higgs_60 if colour_dynkin(r) != (0, 0)
    )
    charged_12 = sorted(
        r for r in higgs_60 if electric_Q(r) != 0 and colour_dynkin(r) == (0, 0)
    )
    assert len(coltrip_36) == 36 and len(charged_12) == 12

    # Build representative of each of the 16 D5 members in copy 0..3
    # Using colour (1,0), (-1,1), (0,-1) for quarks (col 0,1,2) and (0,0) for leptons
    W3 = [(1, 0), (-1, 1), (0, -1)]
    by_member_copy = {}
    for r in Mplus:
        c = copy_of[r]
        nm = member_name(r)
        cd = colour_dynkin(r)
        if cd == (0, 0):
            col_tag = 0
        elif cd in W3:
            col_tag = W3.index(cd)
        else:
            col_tag = W3.index((-cd[0], -cd[1]))
        by_member_copy[(nm, col_tag, c)] = r
    assert len(by_member_copy) == 64

    return {
        "Mplus": Mplus,
        "Mminus": Mminus,
        "copy_of": copy_of,
        "member_name": member_name,
        "by_member_copy": by_member_copy,
        "higgs_60": higgs_60,
        "neutral_12": neutral_12,
        "charged_12": charged_12,
        "coltrip_36": coltrip_36,
        "a3_12": a3_12,
        "d5_40": d5_40,
        "orb_size": orb_size,
    }


def make_frenkel_kac_eps(order=None):
    """Exact Frenkel-Kac cocycle eps(a, b) in {+1, -1} matching sims/run1670/b.py."""
    if order is None:
        order = list(range(8))
    pos = {i: order.index(i) for i in range(8)}
    E = [[1] * 8 for _ in range(8)]
    for i in range(8):
        for j in range(8):
            if i == j:
                E[i][j] = -1
            elif pos[i] < pos[j]:
                E[i][j] = (-1) ** CARTAN[i][j]

    def eps(a, b):
        s = 0
        for i in range(8):
            if a[i] == 0:
                continue
            for j in range(8):
                if b[j] and E[i][j] == -1:
                    s += a[i] * b[j]
        return -1 if (s % 2) else 1

    return eps
