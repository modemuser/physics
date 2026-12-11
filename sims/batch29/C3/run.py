"""C3: The hub's three arms and D4 triality."""
import sys
sys.dont_write_bytecode = True
import os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

import numpy as np
import sympy as sp
from fractions import Fraction as Fr
from collections import Counter
from common import (
    ROOTS, INDEX, CARTAN, TL, OL, OLD, PN, CHI_LIST, P2, P3, P5,
    places, act, inner, inner_q, mat_vec, add, sub, neg
)

def main():
    print("=== C3: HUB D4 TRIALITY AND ARMS ===")
    # Identify hub in CARTAN dynamically
    degs = [sum(1 for j in range(8) if i != j and CARTAN[i, j] != 0) for i in range(8)]
    hub = degs.index(3)
    nbrs = [j for j in range(8) if j != hub and CARTAN[hub, j] != 0]
    print(f"0-indexed hub node: {hub} (Bourbaki {hub+1}), neighbours: {nbrs} (Bourbaki {[n+1 for n in nbrs]})")

    # Compute arm lengths
    for n in nbrs:
        arm = [n]
        prev, cur = hub, n
        while True:
            nxts = [j for j in range(8) if j != cur and j != prev and CARTAN[cur, j] != 0]
            if not nxts:
                break
            prev, cur = cur, nxts[0]
            arm.append(cur)
        print(f"  Arm starting at {n} (Bourbaki {n+1}): length {len(arm)}, nodes {arm} (Bourbaki {[x+1 for x in arm]})")

    d4_nodes = [hub] + nbrs
    print(f"D4 nodes (0-indexed): {d4_nodes}")
    d4_roots = [r for r in ROOTS if all(r[k] == 0 for k in range(8) if k not in d4_nodes)]
    print(f"Number of D4 roots: {len(d4_roots)}")

    # Orthogonal projection matrix onto span(D4 simple roots)
    # Gram matrix of D4 simple roots is CARTAN[np.ix_(d4_nodes, d4_nodes)]
    C_d4 = sp.Matrix([[int(CARTAN[i, j]) for j in d4_nodes] for i in d4_nodes])
    C_d4_inv = C_d4.inv()
    E_d4 = sp.Matrix([[1 if i == d4_nodes[c] else 0 for c in range(4)] for i in range(8)]) # 8x4
    G_8 = sp.Matrix([[int(CARTAN[i, j]) for j in range(8)] for i in range(8)])
    # Projection in simple-root coordinates: P_D4(v) = E_d4 * C_d4_inv * E_d4^T * G_8 * v
    P_D4 = E_d4 * C_d4_inv * E_d4.T * G_8
    assert P_D4 * P_D4 == P_D4

    # 6 outer automorphisms S3 on D4 root lattice (permuting nbrs, fixing hub)
    import itertools
    print("\n1. Action of S3 outer automorphisms on D4 sublattice & extendability to E8:")
    # Basis of span(D4) = simple roots of D4 -> 4x4 matrix permuting nbrs [0,1,2] -> sigma([0,1,2])
    for sigma in itertools.permutations(range(3)):
        # 4x4 on D4 simple coords [hub, nbr0, nbr1, nbr2]
        M4 = np.zeros((4, 4), dtype=np.int64)
        M4[0, 0] = 1
        for a in range(3):
            M4[1 + sigma[a], 1 + a] = 1
        # Order of M4
        cur = np.eye(4, dtype=np.int64)
        ord_m = 0
        for k in range(1, 10):
            cur = cur @ M4
            if np.array_equal(cur, np.eye(4, dtype=np.int64)):
                ord_m = k
                break
        # Check preserves D4 roots
        ok_d4 = True
        for r in d4_roots:
            v4 = np.array([r[k] for k in d4_nodes], dtype=np.int64)
            w4 = M4 @ v4
            w8 = [0]*8
            for idx_k, node_k in enumerate(d4_nodes):
                w8[node_k] = int(w4[idx_k])
            if tuple(w8) not in INDEX:
                ok_d4 = False
        # Can it extend trivially on the other 4 coordinates of D4^perp? Test!
        # Wait: better check if there exists ANY E8 Weyl/automorphism matching M4 on span(D4) and fixing orthogonal complement
        # Check norm preservation when padded with identity on D4_perp
        M_ext = sp.eye(8)
        for i_row, ni in enumerate(d4_nodes):
            pass
        # Compute projection-splitting operator: M_trivial_ext = E_d4 * M4 * C_d4_inv * E_d4^T * G_8 + (I - P_D4)
        M4_sp = sp.Matrix(M4.tolist())
        M_triv = E_d4 * M4_sp * C_d4_inv * E_d4.T * G_8 + (sp.eye(8) - P_D4)
        is_int_ext = all(x.is_Integer for x in M_triv)
        preserves_roots = False
        if is_int_ext:
            M_np = np.array(M_triv.tolist(), dtype=np.int64)
            preserves_roots = all(act(M_np, r) in INDEX for r in ROOTS)
        print(f"  sigma={sigma} (arm perm {[nbrs[a]+1 for a in range(3)]}->{[nbrs[sigma[a]]+1 for a in range(3)]}), order={ord_m}, "
              f"preserves_D4={ok_d4}, trivial_ext_integral={is_int_ext}, preserves_E8_roots={preserves_roots}")

    print("\n2. Projection of the 16 of one TL place (place '1') and of OL copy 1 onto span(D4):")
    P_D4_fr = np.array([[Fr(P_D4[i, j]) for j in range(8)] for i in range(8)], dtype=object)
    place1_16 = [r for r in ROOTS if TL[r].kind in ("Q","u^c","d^c","L","e^c") and places(r)[0] == "1"]
    print(f"  Place-1 matter sample (10-types only + d^c/L starting at '1'):")
    for k in ["Q", "u^c", "e^c", "d^c", "L"]:
        rs = [r for r in ROOTS if TL[r].kind == k and (places(r) == ("1",) or places(r)[0] == "1")]
        sq_norms = Counter(inner_q(mat_vec(P_D4_fr, r), mat_vec(P_D4_fr, r)) for r in rs)
        print(f"    TL {k:4s} (at 1): count={len(rs)}, D4-proj norm^2={dict(sq_norms)}")

    # Check OL copy 1 (full 16!)
    ol_matter_kinds = ("u", "d", "u^c", "d^c", "e", "nu", "e^c", "nu^c")
    ol1 = [r for r in ROOTS if OL[r].generation == 1 and OL[r].kind in ol_matter_kinds]
    print(f"  OL copy 1 roots ({len(ol1)}):")
    sq_ol1 = Counter()
    by_kind = {}
    for r in ol1:
        pr = mat_vec(P_D4_fr, r)
        n2 = inner_q(pr, pr)
        sq_ol1[n2] += 1
        by_kind.setdefault(OL[r].kind, Counter())[n2] += 1
    print(f"    OL copy 1 D4-proj norm^2 total: {dict(sq_ol1)}")
    for k, cnt in sorted(by_kind.items()):
        print(f"      {k:6s}: {dict(cnt)}")

    # Also check D4 weight (pairing with D4 simple roots) of OL copy 1 (16) and S3 action
    print("  D4 Dynkin labels (<r, a_hub>, <r, a_arm1>, <r, a_arm2>, <r, a_arm4>) for OL copy 1 (all 16):")
    d4_arm_order = [hub, nbrs[0], nbrs[1], nbrs[2]]
    E_d4_simple = [tuple(1 if i == k else 0 for i in range(8)) for k in d4_arm_order]
    for r in sorted(ol1, key=lambda x: OL[x].kind):
        w_lbl = tuple(inner(r, e) for e in E_d4_simple)
        print(f"    OL {OL[r].kind:5s}: D4_labels={w_lbl}")

    print("\n3. Five chi projected onto span(D4) vs onto eigenplanes P2, P3, P5:")
    for i, c in enumerate(CHI_LIST):
        pc = mat_vec(P_D4_fr, c)
        n2_d4 = inner_q(pc, pc)
        p2 = inner_q(mat_vec(P2, c), mat_vec(P2, c))
        p3 = inner_q(mat_vec(P3, c), mat_vec(P3, c))
        p5 = inner_q(mat_vec(P5, c), mat_vec(P5, c))
        d4_lbl = tuple(inner(c, e) for e in E_d4_simple)
        print(f"  chi_{PN[i]}: |P_D4|^2={n2_d4}, D4_labels={d4_lbl}, (|P2|^2,|P3|^2,|P5|^2)=({p2},{p3},{p5})")

    print("\n4. Can S3 on D4 rotate the 3 chi projections or mix rings? Compute inner products between P_D4(chi_i):")
    G_d4 = [[inner_q(mat_vec(P_D4_fr, c1), mat_vec(P_D4_fr, c2)) for c2 in CHI_LIST] for c1 in CHI_LIST]
    for i, row in enumerate(G_d4):
        print(f"  chi_{PN[i]}: {[str(x) for x in row]}")

    # Check if CRY-061 D4xD4 triality acts as order-3 on anything in TL
    # Actually find all D4 roots orthogonal to our hub D4
    d4_perp_roots = [r for r in ROOTS if all(inner(r, e) == 0 for e in E_d4_simple)]
    print(f"\n  Number of roots orthogonal to hub D4 (the second D4!): {len(d4_perp_roots)}")
    # Verify D4xD4 blocks (24 + 24 + 3*64)
    rest = [r for r in ROOTS if r not in d4_roots and r not in d4_perp_roots]
    # Check coset of each of 192 modulo D4_root + D4_perp_root parity/labels:
    # Triality class on hub D4: pairing mod 2 or sum of arm labels:
    classes = Counter()
    for r in rest:
        w = tuple(inner(r, e) for e in E_d4_simple)
        # D4 weight lattice mod root lattice: (w1+w2, w2+w3) mod 2
        c_hub = ((w[1] + w[2]) % 2, (w[2] + w[3]) % 2, (w[1] + w[3]) % 2)
        classes[c_hub] += 1
    print(f"  192 roots outside D4xD4 split by hub-D4 triality coset: {dict(classes)}")
    for c_cos in sorted(classes.keys()):
        by_tl = Counter(TL[r].kind for r in rest if (lambda w: ((w[1]+w[2])%2,(w[2]+w[3])%2,(w[1]+w[3])%2))(tuple(inner(r,e) for e in E_d4_simple)) == c_cos)
        print(f"    coset {c_cos}: {dict(by_tl)}")

if __name__ == "__main__":
    main()
