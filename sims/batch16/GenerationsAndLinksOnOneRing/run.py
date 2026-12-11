#!/usr/bin/env python3
"""B6 GenerationsAndLinksOnOneRing: E12 and E13 arm objects, eps_5 - theta as an E8 weight,
H_12 on all 240 roots (place 4, Reading A and Reading B), 126/114 vs CRY-1106 bit g, and H_13^5."""
import sys, json, collections, time
sys.dont_write_bytecode = True
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/batch9")
sys.path.insert(0, ROOT + "/sims/batch7")
import numpy as np, sympy as sp
from fractions import Fraction as Fr
from pathlib import Path
import lib_batch9 as ln9

D = Path(__file__).resolve().parent
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
T0 = time.time()

R8 = np.array(ln9.ROOTS, dtype=np.int64); N_ROOT = 240
C8 = ln9.C8.astype(np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R8)}
THETA8 = ln9.THETA8.astype(np.int64)
W = ln9.W_MAT.astype(np.int64)
H8 = ln9.H0_MAT.astype(np.int64)
g8 = np.array(ln9.RB['g8'], dtype=np.int64)
LA = ln9.RA['labels']; LB = ln9.RB['labels']

def cart(n):
    G = np.eye(n, dtype=np.int64) * 2
    for a, b in [(1, 3), (3, 4), (2, 4)] + [(k, k + 1) for k in range(4, n)]:
        G[a-1, b-1] = G[b-1, a-1] = -1
    return G
def Sm(G, i):
    M = np.eye(len(G), dtype=np.int64); M[i-1, :] -= G[i-1]; return M
def wordM(G, ws):
    M = np.eye(len(G), dtype=np.int64)
    for k in ws: M = Sm(G, k) @ M
    return M
def hubless(n): return [2, 3, 5, 1] + list(range(6, n + 1))

def eps_vectors(n):
    m = n - 4; G = cart(n)
    A = sp.Matrix(G[4:, 4:].tolist()).inv()
    E = []
    e0 = [Fr(0)]*4 + [Fr(-int(A[0, j].p), int(A[0, j].q)) for j in range(m)]
    E.append(e0)
    for a in range(1, m + 1):
        e = E[-1][:]; e[3 + a] += 1; E.append(e)
    return E

def link(n, j):
    v = [0] * n
    for i in range(8): v[i] = -int(THETA8[i])
    for k in range(9, 9 + j): v[k - 1] = -1
    return v

def split_basis(n):
    cols = [[1 if i == k else 0 for i in range(n)] for k in range(8)] + [link(n, j) for j in range(1, n - 7)]
    return sp.Matrix(cols).T

def place_of_A(lbl):
    yp = lbl['yp']
    v5 = [int(round(5 * x)) for x in yp]
    a = set(abs(x) for x in v5)
    if all(x == 0 for x in v5): return ()
    if 5 in a: return tuple(i for i in range(5) if abs(v5[i]) == 5)
    if 4 in a: return tuple(i for i in range(5) if abs(v5[i]) == 4)
    if 3 in a: return tuple(i for i in range(5) if abs(v5[i]) == 3)
    return ()

def descr_A(i):
    l = LA[i]
    return f"{l['kind']}@{place_of_A(l)}(Q={l['Q']})"
def descr_B(i):
    l = LB[i]
    nm = l.get('name') or l.get('cls') or 'other'
    return f"{nm}[cp={l.get('copy',0)},Q={l.get('Q','')}]"

# ======================================================================
# (a) eps_5 - theta as an E8 label (weight), pairings with all 240 roots
# ======================================================================
say("=== (a) eps_5 - theta as an E8 weight (E12 and E13) ===")
a_res = {}
for n in (12, 13):
    G = cart(n)
    E = eps_vectors(n)
    B = split_basis(n); Bi = B.inv()
    # eps_5 is E[4]; decompose eps_5 - theta in split basis (E8, links)
    th_n = [Fr(int(THETA8[i])) for i in range(8)] + [Fr(0)] * (n - 8)
    v_full = [E[4][i] - th_n[i] for i in range(n)]
    c_split = Bi * sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in v_full])
    e8_part = [Fr(int(c_split[i].p), int(c_split[i].q)) for i in range(8)]
    lk_part = [Fr(int(c_split[8 + j].p), int(c_split[8 + j].q)) for j in range(n - 8)]
    # Fundamental weight coordinates of e8_part: w_i = <alpha_i, e8_part>
    fw = [sum(Fr(int(C8[i, j])) * e8_part[j] for j in range(8)) for i in range(8)]
    norm_e8 = sum(Fr(int(C8[i, j])) * e8_part[i] * e8_part[j] for i in range(8) for j in range(8))
    norm_full = sum(Fr(int(G[i, j])) * v_full[i] * v_full[j] for i in range(n) for j in range(n))
    # Pairings with all 240 E8 roots (note <r, n_k> = 0, so <r, v_full> = <r, e8_part>)
    pairings = [sum(Fr(int(R8[idx][i])) * fw[i] for i in range(8)) for idx in range(N_ROOT)]
    vals = sorted(set(pairings))
    int_roots = [idx for idx, p in enumerate(pairings) if p.denominator == 1]
    say(f"E{n} (ring {n-3}): eps_5 - theta E8-part simple coords = {[str(x) for x in e8_part]}")
    say(f"  link part = {[str(x) for x in lk_part]}; E8 norm^2 = {norm_e8}; full norm^2 = {norm_full}")
    say(f"  fundamental weight coords <alpha_i, eps_5 - theta> = {[str(x) for x in fw]}")
    say(f"  distinct pairings with 240 E8 roots ({len(vals)}): {[str(v) for v in vals]}")
    say(f"  integer pairings: {len(int_roots)} of 240 roots")
    # Breakdown by Reading A kind & place, and Reading B name & copy:
    by_A = collections.defaultdict(list)
    for idx in range(N_ROOT):
        by_A[(LA[idx]['kind'], place_of_A(LA[idx]))].append(str(pairings[idx]))
    by_A_int = {f"{k}@{p}": dict(collections.Counter(vs)) for (k, p), vs in sorted(by_A.items()) if all('/' not in v for v in vs)}
    by_A_frac = {f"{k}@{p}": dict(collections.Counter(vs)) for (k, p), vs in sorted(by_A.items()) if any('/' in v for v in vs)}
    say(f"  Reading A kinds/places with ALL integer pairings ({len(by_A_int)} groups): {by_A_int}")
    say(f"  Reading A sample fractional groups (first 8 of {len(by_A_frac)}): {dict(list(by_A_frac.items())[:8])}")
    by_B = collections.defaultdict(list)
    for idx in range(N_ROOT):
        l = LB[idx]; nm = l.get('name') or l.get('cls') or 'other'
        by_B[(str(nm), l.get('copy', 0))].append(str(pairings[idx]))
    by_B_int = {f"{nm}[{cp}]": dict(collections.Counter(vs)) for (nm, cp), vs in sorted(by_B.items()) if all('/' not in v for v in vs)}
    say(f"  Reading B name[copy] with ALL integer pairings ({len(by_B_int)} groups): {by_B_int}")
    a_res[n] = dict(e8_part=[str(x) for x in e8_part], lk_part=[str(x) for x in lk_part],
                    fw=[str(x) for x in fw], norm_e8=str(norm_e8), norm_full=str(norm_full),
                    vals=[str(v) for v in vals], n_int=len(int_roots),
                    int_A=by_A_int, int_B=by_B_int)

# Wait: check ALSO eps_a - theta for a = 1..5 in E12/E13: in fact eps_1..5 differ by roots alpha_5..8, so integer pairing set is identical for ALL eps_a - theta!
say("  Note: eps_1..eps_5 differ by E8 roots, so <r, eps_a - theta> mod 1 is identical for all a = 1..5!")

# ======================================================================
# (b) H_12 on all 240 E8 roots (and specifically place 4 matter roots & Reading B copies)
# ======================================================================
say("\n=== (b) H_12 action on E8 roots (126 staying vs 114 leaving) ===")
G12 = cart(12); H12 = wordM(G12, hubless(12))
B12 = split_basis(12); B12_inv = np.array(B12.inv().tolist(), dtype=object) # exact Fractions
def to_split12(vec12):
    c = sp.Matrix(B12.inv()) * sp.Matrix([int(x) for x in vec12])
    return [int(x) for x in c[:8]], [int(x) for x in c[8:]]

stay_12 = []; leave_12 = []
leave_transitions_A = collections.Counter()
leave_transitions_B = collections.Counter()
place4_matter = []

for idx in range(N_ROOT):
    r8 = R8[idx]
    v12 = np.concatenate([r8, np.zeros(4, dtype=np.int64)])
    im12 = H12 @ v12
    e8p, lkp = to_split12(im12)
    if all(x == 0 for x in lkp):
        assert tuple(e8p) in IDX
        stay_12.append((idx, IDX[tuple(e8p)]))
    else:
        in_R8 = tuple(e8p) in IDX
        e8_idx = IDX[tuple(e8p)] if in_R8 else None
        leave_12.append((idx, e8_idx, e8p, lkp))
        if in_R8:
            leave_transitions_A[(LA[idx]['kind'], place_of_A(LA[idx]), LA[e8_idx]['kind'], place_of_A(LA[e8_idx]), tuple(lkp))] += 1
            nm1 = LB[idx].get('name') or LB[idx].get('cls'); cp1 = LB[idx].get('copy', 0)
            nm2 = LB[e8_idx].get('name') or LB[e8_idx].get('cls'); cp2 = LB[e8_idx].get('copy', 0)
            leave_transitions_B[(str(nm1), cp1, str(nm2), cp2, tuple(lkp))] += 1
        else:
            leave_transitions_A[(LA[idx]['kind'], place_of_A(LA[idx]), 'ZERO_E8', (), tuple(lkp))] += 1
            nm1 = LB[idx].get('name') or LB[idx].get('cls'); cp1 = LB[idx].get('copy', 0)
            leave_transitions_B[(str(nm1), cp1, 'ZERO_E8', 0, tuple(lkp))] += 1
    # Check Reading A matter roots touching place 4 (0-indexed 4)
    pl = place_of_A(LA[idx])
    if 4 in pl and LA[idx]['kind'] in ('Q', 'u^c', 'd^c', 'L', 'e^c', 'Qbar', 'ubar', 'dbar', 'Lbar', 'ebar'):
        place4_matter.append((idx, descr_A(idx), 'STAY' if all(x==0 for x in lkp) else 'LEAVE',
                              descr_A(IDX[tuple(e8p)]) if tuple(e8p) in IDX else f"E8={e8p}", lkp))

say(f"H_12: stay = {len(stay_12)}, leave = {len(leave_12)}")
say(f"  Leaving roots whose E8-part in split basis is a root of E8: {sum(1 for x in leave_12 if x[1] is not None)} / {len(leave_12)}; E8=0: {sum(1 for x in leave_12 if x[2] == [0]*8)}")
link_parts_dist = collections.Counter(tuple(x[3]) for x in leave_12)
say(f"  Distinct link parts n_1..n_4 on leaving roots: {dict(link_parts_dist)}")
say(f"  Reading A matter roots touching place 4 ({len(place4_matter)} roots):")
for row in place4_matter[:24]:
    say(f"    r={row[0]:3d} {row[1]:22s} -> {row[2]:5s} | E8: {row[3]:22s} | links: {row[4]}")
if len(place4_matter) > 24:
    say(f"    ... ({len(place4_matter)} total; summary of stay/leave on place 4: {collections.Counter(r[2] for r in place4_matter)})")
say(f"  Top Reading A transitions on leaving roots (kind@place -> kind'@place', link):")
for k, cnt in leave_transitions_A.most_common(20):
    say(f"    {cnt:3d}x  {k[0]}@{k[1]} -> {k[2]}@{k[3]}  + links {k[4]}")
say(f"  Top Reading B transitions on leaving roots (name[cp] -> name'[cp'], link):")
for k, cnt in leave_transitions_B.most_common(20):
    say(f"    {cnt:3d}x  {k[0]}[{k[1]}] -> {k[2]}[{k[3]}]  + links {k[4]}")

# ======================================================================
# (c) 126 staying / 114 leaving under H_n (n=10..13) vs CRY-1106's bit g
# ======================================================================
say("\n=== (c) Exact comparison of H_n's 126/114 with CRY-1106's bit g ===")
g_W = np.array([int((W @ r) @ C8 @ THETA8) for r in R8])         # CRY-1106 bit g = <W r, theta>
g_H8 = np.array([int((H8 @ r) @ C8 @ THETA8) for r in R8])        # <H8 r, theta>
# Also check <r, alpha_4>, <r, alpha_5+...+alpha_8>, <H8 r, g8 theta> (= <r, alpha_4> in Batch 15 A4!)
g_a4 = np.array([int(r @ C8[:, 3]) for r in R8])                  # <r, alpha_4>
vBit_W = np.rint(np.linalg.inv(W).T @ C8 @ THETA8).astype(np.int64) # not needed, use (W @ r) @ C8 @ THETA8
# Find exact root u in E8 such that <r, u> = 0 iff H_12 r in E8!
stay_set12 = {x[0] for x in stay_12}
c_res = {}
for n in (10, 11, 12, 13):
    Hn = wordM(cart(n), hubless(n))
    Rn = np.hstack([R8, np.zeros((N_ROOT, n - 8), dtype=np.int64)])
    im = (Hn @ Rn.T).T
    stay_n = {i for i in range(N_ROOT) if (im[i, 8:] == 0).all()}
    orth_roots = [i for i in range(N_ROOT) if all((int(R8[j] @ C8 @ R8[i]) == 0) == (j in stay_n) for j in range(N_ROOT))]
    eq_gW = (stay_n == {i for i in range(N_ROOT) if g_W[i] == 0})
    eq_gH8 = (stay_n == {i for i in range(N_ROOT) if g_H8[i] == 0})
    eq_ga4 = (stay_n == {i for i in range(N_ROOT) if g_a4[i] == 0})
    # Check <H_n r, theta> vs <r, orth_root>
    say(f"  H_{n}: |stay|={len(stay_n)}, same as H_12={stay_n == stay_set12}, same as g_W==0: {eq_gW}, g_H8==0: {eq_gH8}, <r,alpha_4>==0: {eq_ga4}")
    say(f"    exact orthogonal E8 root(s) defining stay set: {[R8[i].tolist() for i in orth_roots]}")
    if orth_roots:
        u0 = R8[orth_roots[0]]
        say(f"    Reading A label of orth root: {descr_A(orth_roots[0])}; Reading B: {descr_B(orth_roots[0])}")
        say(f"    Overlap with g_W == 0 ({len(stay_n & {i for i in range(N_ROOT) if g_W[i]==0})}/126), with g_a4 == 0 ({len(stay_n & {i for i in range(N_ROOT) if g_a4[i]==0})}/126)")
    c_res[n] = dict(stay_count=len(stay_n), eq_H12=(stay_n == stay_set12), eq_gW=eq_gW, eq_gH8=eq_gH8,
                    eq_ga4=eq_ga4, orth_roots=[R8[i].tolist() for i in orth_roots])

# ======================================================================
# (d) E_13: H_13^5 on the ten objects, 240 E8 roots, and 5 links n_1..n_5
# ======================================================================
say("\n=== (d) E_13: H_13^5 action on 240 E8 roots and 5 links n_1..n_5 ===")
G13 = cart(13); H13 = wordM(G13, hubless(13))
H13_5 = np.linalg.matrix_power(H13, 5)
H13_10 = np.linalg.matrix_power(H13, 10)
B13 = split_basis(13); B13_inv = sp.Matrix(B13).inv()
def to_split13(vec13):
    c = B13_inv * sp.Matrix([int(x) for x in vec13])
    return [int(x) for x in c[:8]], [int(x) for x in c[8:]]

# Check order of H_13^5 on E13, on E8, on links:
say(f"  H_13^5 order: (H_13^5)^2 == I_13? {bool((H13_10 == np.eye(13, dtype=np.int64)).all())}; (H_13^5)^6 == I_13? {bool((np.linalg.matrix_power(H13_5, 6) == np.eye(13, dtype=np.int64)).all())}")

# Action of H_13^5 on the 5 links n_1..n_5:
say("  H_13^5 on the 5 null links n_1..n_5:")
links13 = [link(13, j) for j in range(1, 6)]
link_imgs = []
for j, lj in enumerate(links13):
    im = H13_5 @ np.array(lj, dtype=np.int64)
    e8p, lkp = to_split13(im)
    im2 = H13_10 @ np.array(lj, dtype=np.int64)
    e8p2, lkp2 = to_split13(im2)
    is_e8_root = tuple(e8p) in IDX
    say(f"    H_13^5(n_{j+1}): E8={e8p} ({descr_A(IDX[tuple(e8p)]) if is_e8_root else 'not root'}), links={lkp} | H_13^10(n_{j+1}): E8={e8p2}, links={lkp2}")
    link_imgs.append(dict(link=j+1, e8=e8p, links=lkp, e8_2=e8p2, links_2=lkp2))

# Action of H_13^5 on the 240 E8 roots:
stay_5 = []; zero_e8_5 = []; root_e8_5 = []
h5_link_patterns = collections.Counter()
h5_kind_trans = collections.Counter()
for idx in range(N_ROOT):
    im = H13_5 @ np.concatenate([R8[idx], np.zeros(5, dtype=np.int64)])
    e8p, lkp = to_split13(im)
    if all(x == 0 for x in lkp):
        stay_5.append((idx, IDX[tuple(e8p)]))
    elif all(x == 0 for x in e8p):
        zero_e8_5.append((idx, lkp))
    elif tuple(e8p) in IDX:
        e8i = IDX[tuple(e8p)]
        root_e8_5.append((idx, e8i, lkp))
        h5_kind_trans[(LA[idx]['kind'], place_of_A(LA[idx]), LA[e8i]['kind'], place_of_A(LA[e8i]))] += 1
    h5_link_patterns[tuple(lkp)] += 1

say(f"  H_13^5 on 240 E8 roots: stay in E8 = {len(stay_5)}, E8-part=0 (pure link!) = {len(zero_e8_5)}, E8-part=root + link = {len(root_e8_5)}")
say(f"  All 8 staying roots under H_13^5:")
for i, j in stay_5:
    say(f"    r={i:3d} {descr_A(i):22s} / {descr_B(i):20s} -> r={j:3d} {descr_A(j):22s} / {descr_B(j):20s}")
say(f"  All pure-link images (E8-part=0) under H_13^5 ({len(zero_e8_5)}):")
for i, lkp in zero_e8_5[:20]:
    say(f"    r={i:3d} {descr_A(i):22s} / {descr_B(i):20s} -> links {lkp}")
say(f"  Distinct link-part vectors in H_13^5(R8) (top 12): {h5_link_patterns.most_common(12)}")
say(f"  H_13^10 on 240 E8 roots: stays in E8 = {sum(1 for i in range(N_ROOT) if all(x==0 for x in to_split13(H13_10 @ np.concatenate([R8[i], np.zeros(5, dtype=np.int64)]))[1]))}, fixed = {sum(1 for i in range(N_ROOT) if (H13_10 @ np.concatenate([R8[i], np.zeros(5, dtype=np.int64)]) == np.concatenate([R8[i], np.zeros(5, dtype=np.int64)])).all())}")

RES = dict(a=a_res, b=dict(stay=len(stay_12), leave=len(leave_12), link_parts={str(k): v for k, v in link_parts_dist.items()},
                           top_A={str(k): v for k, v in leave_transitions_A.most_common(20)},
                           top_B={str(k): v for k, v in leave_transitions_B.most_common(20)}),
           c=c_res, d=dict(stay_5=len(stay_5), zero_e8_5=len(zero_e8_5), root_e8_5=len(root_e8_5), links=link_imgs))
json.dump(RES, open(D / "results.json", "w"), indent=1)
(D / "out.txt").write_text("\n".join(OUT) + "\n")
say(f"\nDone in {time.time()-T0:.1f}s")
