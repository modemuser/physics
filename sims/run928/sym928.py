"""Run 928: diagonal sign automorphisms of the structure constants, and which sign walls they flip.

A diagonal map x_a -> d_a x_a (d_a = +-1) is a Lie algebra automorphism iff d_a d_b d_c = 1 for every
nonzero f_abc. It commutes with a diagonal inertia, so it is a symmetry of the Euler top, and it fixes the
energy and every Casimir. Over F2 (d = (-1)^x): x_a + x_b + x_c = 0 for every nonzero triple.
A sign wall NAND(M_a > 0, M_b > 0) has P(heat | conserved values) = 3/4 exactly if (i) some automorphism
flips M_a alone and some flips M_a M_b (x_a + x_b = 1), and the law on each shell is symmetric (it is, for the
sphere start, because the start law is invariant). Time reversal M -> -M also preserves E and the even Casimirs.
"""
import json
import os
import sys

import numpy as np

import roof928


def f2_nullspace(rows, n):
    """rows: (m, n) 0/1 array. Basis of {x : rows x = 0 mod 2} as (k, n) array."""
    A = (np.asarray(rows) % 2).astype(np.uint8)
    piv_cols = []
    r = 0
    A = A.copy()
    for col in range(n):
        if r >= A.shape[0]:
            break
        hits = np.nonzero(A[r:, col])[0]
        if len(hits) == 0:
            continue
        p = r + hits[0]
        A[[r, p]] = A[[p, r]]
        others = np.nonzero(A[:, col])[0]
        others = others[others != r]
        A[others] ^= A[r]
        piv_cols.append(col)
        r += 1
    free = [c for c in range(n) if c not in set(piv_cols)]
    basis = []
    for fcol in free:
        x = np.zeros(n, np.uint8)
        x[fcol] = 1
        for i, pc in enumerate(piv_cols):
            x[pc] = A[i, fcol]
        basis.append(x)
    return np.array(basis, dtype=np.uint8).reshape(-1, n)


def automorphisms(name):
    alg = roof928.algebra(name)
    n = alg["n"]
    trip = np.unique(np.sort(np.stack([alg["a"], alg["b"], alg["c"]], 1), axis=1), axis=0)
    rows = np.zeros((len(trip), n), np.uint8)
    for i, (a, b, c) in enumerate(trip):
        rows[i, a] ^= 1; rows[i, b] ^= 1; rows[i, c] ^= 1
    B = f2_nullspace(rows, n)
    # verify every basis vector
    for x in B:
        d = 1 - 2 * x.astype(int)
        assert np.all(d[alg["a"]] * d[alg["b"]] * d[alg["c"]] == 1)
    return B


def flippable(B, a, b):
    """Is there x in span(B) with x_a + x_b = 1?  (span contains such x iff some basis vector has it)."""
    return bool(np.any((B[:, a] ^ B[:, b]) == 1))


def single_flippable(B, a):
    return bool(np.any(B[:, a] == 1))


def report(name):
    alg = roof928.algebra(name)
    n = alg["n"]
    B = automorphisms(name)
    res = {"alg": name, "D": n, "aut_group_rank": int(len(B)), "aut_group_order": f"2^{len(B)}"}
    res["single_unflippable"] = [alg["labels"][a] for a in range(n) if not single_flippable(B, a)]
    for pname, P in roof928.pairings(name, n).items():
        bad = [(alg["labels"][a], alg["labels"][b]) for a, b in P if not flippable(B, a, b)]
        res["pairs_" + pname] = {"walls": int(len(P)), "unflippable": bad}
    return res


if __name__ == "__main__":
    out = {}
    for name in sys.argv[1:] or ["so8", "so16", "e8"]:
        out[name] = report(name)
        print(json.dumps(out[name]))
    json.dump(out, open(os.path.join(roof928.HERE, "results", "symmetry.json"), "w"), indent=1)


def so_inner_check(m):
    """so(m), m even: conjugation by diag(d) with det d = +1 (inner; fixes the Pfaffian too).
    Check every generic wall and every single component is flipped by one of them."""
    alg = roof928.algebra(f"so{m}")
    import itertools
    idx = list(itertools.combinations(range(m), 2))
    P = roof928.pairings(f"so{m}", alg["n"])["generic"]
    ok_pairs = np.zeros(len(P), bool); ok_single = np.zeros(alg["n"], bool)
    rng = np.random.default_rng(0)
    for _ in range(4000):
        d = rng.choice([-1, 1], m)
        if np.prod(d) != 1:
            continue
        x = np.array([d[i] * d[j] for i, j in idx])
        ok_single |= x == -1
        ok_pairs |= x[P[:, 0]] * x[P[:, 1]] == -1
    return bool(ok_single.all()), bool(ok_pairs.all())


if __name__ == "__main__":
    for m in (8, 16):
        print(f"so({m}) det=+1 flips: every single, every generic wall:", so_inner_check(m))
