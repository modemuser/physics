"""Shared exact primitives for Batch 29 runs (Parts A-D).
Exact arithmetic (int, Fraction, sympy). Does not edit src/python/physics/.
"""
from __future__ import annotations

import sys
import os
import json
import itertools
from fractions import Fraction as Fr
from collections import Counter, defaultdict

sys.dont_write_bytecode = True

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

import numpy as np
import sympy as sp

from physics import e8, tick, labels, hinge, frame, spacetime
from physics.e8 import ROOTS, INDEX, CARTAN, THETA, act, neg, inner

ZERO = (0,) * 8
DAY = 30
W_STD = tick.tick_matrix(tick.STANDARD_ORDER)
BVEC = tick.day_vector(tick.STANDARD_ORDER)

TL = {r: labels.tick_frame_label(r) for r in ROOTS}
OL = {r: labels.old_label(r) for r in ROOTS}

with open(os.path.join(ROOT, "sims/run1937/results.json")) as _f:
    GN_MAT = np.array(json.load(_f)["gN_matrix"], dtype=np.int64)
OLD = {r: OL[act(GN_MAT, r)] for r in ROOTS}

PN = ["1", "2", "3", "4", "X"]
IDX = {n: i for i, n in enumerate(PN)}


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def places(r):
    tl = TL[r].generation
    if tl is None:
        return ()
    if tl[0] == "1":
        return (PN[tl[1]],)
    if tl[0] == "2":
        return tuple(sorted((PN[i] for i in tl[1]), key=IDX.get))
    return (PN[tl[1]], PN[tl[2]])


def cls(r):
    k = TL[r].kind
    return "gauge" if k in ("W", "X", "gluon") else "mover" if k == "nu^c/singlet" else "matter"


def ckey(r):
    y = labels._y(r, labels.CS5)[:3]
    m = sum(y) / 3
    return tuple(int(3 * (x - m)) for x in y)


# Five chi in standard order (1, 2, 3, 4, X)
CHI_LIST = sorted([r for r in ROOTS if TL[r].kind == "e^c"], key=lambda r: TL[r].generation[1])
CHI = {PN[i]: CHI_LIST[i] for i in range(5)}
assert len(CHI_LIST) == 5
assert add(add(CHI_LIST[0], CHI_LIST[1]), add(add(CHI_LIST[2], CHI_LIST[3]), CHI_LIST[4])) == neg(BVEC)
for _i in range(5):
    assert act(W_STD, CHI_LIST[_i]) == CHI_LIST[(_i + 1) % 5]
    for _j in range(5):
        if _i != _j:
            assert inner(CHI_LIST[_i], CHI_LIST[_j]) == 1

MOV = {places(r): r for r in ROOTS if cls(r) == "mover"}
PAIRS = [tuple(c) for c in itertools.combinations(PN, 2)]
L0 = {places(r): r for r in ROOTS if TL[r].kind == "L" and TL[r].charge == 0}
LB0 = {p: neg(r) for p, r in L0.items()}
assert len(MOV) == 20 and len(L0) == 10


# Exact rational projectors for W_STD on 8D root coordinates
def _build_projectors():
    W_pows = [np.eye(8, dtype=object)]
    W_obj = W_STD.astype(object)
    for _ in range(DAY - 1):
        W_pows.append(W_pows[-1] @ W_obj)
    P1 = np.zeros((8, 8), dtype=object)
    P2 = np.zeros((8, 8), dtype=object)
    P3 = np.zeros((8, 8), dtype=object)
    for i in range(8):
        for j in range(8):
            P1[i, j] = Fr(sum(int(W_pows[t][i, j]) for t in range(DAY)), DAY)
            P2[i, j] = Fr(sum((1 if t % 2 == 0 else -1) * int(W_pows[t][i, j]) for t in range(DAY)), DAY)
            P3[i, j] = Fr(sum((2 if t % 3 == 0 else -1) * int(W_pows[t][i, j]) for t in range(DAY)), DAY)
    I8 = np.array([[Fr(1 if i == j else 0) for j in range(8)] for i in range(8)], dtype=object)
    P5 = I8 - P1 - P2 - P3
    return P1, P2, P3, P5


P1, P2, P3, P5 = _build_projectors()


def mat_vec(M, v):
    return tuple(sum(M[i, j] * Fr(v[j]) for j in range(len(v))) for i in range(len(M)))


def inner_q(u, v):
    return sum(Fr(u[i]) * int(CARTAN[i, j]) * Fr(v[j]) for i in range(8) for j in range(8) if CARTAN[i, j] != 0)


def ripple_parts(v):
    """Exact (v_drift, r2, r3, r5, r_tot) in Fractions for any 8D vector v."""
    f = inner_q(v, BVEC)
    vd = f / DAY
    v2 = mat_vec(P2, v)
    v3 = mat_vec(P3, v)
    v5 = mat_vec(P5, v)
    r2 = inner_q(v2, v2) / 2
    r3 = inner_q(v3, v3) / 3
    r5 = inner_q(v5, v5) / 5
    return vd, r2, r3, r5, r2 + r3 + r5


# Frenkel-Kac cocycle (run 1959 / 1963 standard orientation)
ADJ = [(i, j) for i in range(8) for j in range(8) if i != j and CARTAN[i][j] == -1]


def make_eps(rank_of_node=None, flip=None):
    if rank_of_node is None:
        rank_of_node = list(range(8))
    first = [(i, j) for (i, j) in ADJ if rank_of_node[i] < rank_of_node[j]]

    def eps(a, b):
        n = sum(a[i] * b[i] for i in range(8)) + sum(a[i] * b[j] for i, j in first)
        s = -1 if n % 2 else 1
        if flip is not None:
            c = add(a, b)
            s *= flip[a] * flip[b] * (flip[c] if c in flip else 1)
        return s

    return eps


EPS0 = make_eps()


def load_pdg_guide():
    """Load PDG masses strictly from repo JSON files (guide, not a result)."""
    files = {
        "e": ("sims/run1926/pdg/S003.json", "S003M", 1.0),
        "mu": ("sims/run1926/pdg/S004.json", "S004M", 1.0),
        "tau": ("sims/run1926/pdg/S035.json", "S035M", 1.0),
        "d": ("sims/run1926/pdg/Q001.json", "Q001M", 1.0),
        "u": ("sims/run1926/pdg/Q002.json", "Q002M", 1.0),
        "s": ("sims/run1926/pdg/Q003.json", "Q003M", 1.0),
        "c": ("sims/run1926/pdg/Q004.json", "Q004M", 1000.0),   # GeV -> MeV
        "b": ("sims/run1926/pdg/Q005.json", "Q005M", 1000.0),   # GeV -> MeV
        "t": ("sims/run1926/pdg/Q007.json", "Q007TP", 1000.0),  # GeV -> MeV
    }
    out = {}
    for k, (rel, pid, scale) in files.items():
        with open(os.path.join(ROOT, rel)) as f:
            d = json.load(f)
        for pr in d["summaries"]["properties"]:
            if pr["pdgid"] == pid:
                v = pr["pdg_values"][0]
                out[k] = {
                    "MeV": float(v["value"]) * scale,
                    "text": v["value_text"],
                    "unit": v["unit"],
                    "source": rel,
                    "pdgid": pid,
                }
                break
    return out


def inv_mat_int(g):
    Ci = np.array(e8.exact_inverse(CARTAN.tolist()), dtype=object)
    M = Ci.dot(g.T.astype(object)).dot(CARTAN.astype(object))
    return np.array([[int(x) for x in row] for row in M], dtype=np.int64)
