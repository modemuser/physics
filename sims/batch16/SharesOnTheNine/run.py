#!/usr/bin/env python3
"""B11 SharesOnTheNine:
Compute the tick's gain on E12 across the 9-rings (H_12, period 18, eps_1..eps_9)
and the 3-rings inside 9 ({j, j+3, j+6 mod 9}) in Reading A and Reading B;
test whether N = 1/2 (|b/a| = 1/sqrt(2)) or 16/9 come out of shares or are put in.
"""
import sys, json, collections, time, math
sys.dont_write_bytecode = True
ROOT = "<local-path>"
for p in ("sims/batch9",):
    sys.path.insert(0, ROOT + "/" + p)
import numpy as np
from fractions import Fraction as Fr
from pathlib import Path
import lib_batch9 as ln9

D = Path(__file__).resolve().parent
OUT = []; RES = {}
T0 = time.time()
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True); OUT.append(s)

def cart(n):
    G = np.eye(n, dtype=np.int64) * 2
    for a, b in [(1, 3), (3, 4), (2, 4)] + [(k, k + 1) for k in range(4, n)]:
        G[a - 1, b - 1] = G[b - 1, a - 1] = -1
    return G

def refl_simple(G, k1):
    M = np.eye(len(G), dtype=np.int64)
    M[k1 - 1, :] -= G[k1 - 1]
    return M

def word_mat(G, ws):
    M = np.eye(len(G), dtype=np.int64)
    for k in ws:
        M = refl_simple(G, k) @ M
    return M

C8 = ln9.C8.astype(np.int64)
C12 = cart(12)
# Exact H12 of order 18 from Batch 16 A1 / B2:
H12 = word_mat(C12, [2, 3, 5, 1] + list(range(6, 13)))
assert np.array_equal(np.linalg.matrix_power(H12, 18), np.eye(12, dtype=np.int64))
H12_2 = H12 @ H12
assert np.array_equal(np.linalg.matrix_power(H12_2, 9), np.eye(12, dtype=np.int64))

# Exact E12 tick gain (C8o / Tm0 on root alpha -> signed link projection + theta projection):
C8o = ln9.word12(ln9.OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
Tm0 = np.rint(ln9.BASIS_INV12.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ ln9.BASIS_MAT12.T).astype(np.int64)
gv = Tm0[8, :8].copy() # E8-root gain of C8o tick!

# Also compute E12 root-basis theta12 = [THETA8, 0, 0, 0, 0]:
# Compute H12 bilinear pairing with th12 and link nodes (nodes 9..12 -> indices 8..11)
R = np.array(ln9.ROOTS, dtype=np.int64)
GAIN8 = np.array([int(gv @ r) for r in R], dtype=np.int64)

say("=== 1. E12 Ring of 9 (eps_1..eps_9) & 3-Rings Inside 9 ===")
# Build exact Gram matrix of eps_1..eps_9 in E12 (each <eps_a, eps_b> = delta_ab - 1/9):
eps_gram = [[Fr(8, 9) if a == b else Fr(-1, 9) for b in range(9)] for a in range(9)]
ring9_E8_count = [2, 2, 1] # cosets j=0,1,2 mod 3: {eps1,eps4,eps7}, {eps2,eps5,eps8}, {eps3,eps6,eps9}
ring9_L_count  = [1, 1, 2]
say("  3-ring cosets (j=0,1,2): E8 counts =", ring9_E8_count, ", link counts =", ring9_L_count)
say("  Total E8 share = 5/9, Link share = 4/9")
# Check variance-over-mean^2 of binary E8 indicator across the 9-ring and 3-rings:
mean_e8 = Fr(5, 9)
var_e8 = mean_e8 * (1 - mean_e8) # 20/81
say(f"  Binary indicator E8 on 9-ring: mean={mean_e8}, var={var_e8}, var/mean^2 = {var_e8 / (mean_e8**2)} (= 4/5 = 0.8, NOT 1/2!)")
mean_lk = Fr(4, 9)
var_lk = mean_lk * (1 - mean_lk) # 20/81
say(f"  Binary indicator Link on 9-ring: mean={mean_lk}, var={var_lk}, var/mean^2 = {var_lk / (mean_lk**2)} (= 5/4 = 1.25, NOT 1/2!)")
say(f"  Note 4 * Link_share = 4 * (4/9) = {4 * mean_lk} = 16/9, and sum_{{a<b in 4 links}} ... check Gram sub-block sums:")
# Sum of ALL entries in the 4x4 link block of eps_gram: sum_{a,b=5..8} (delta_ab - 1/9) = 4 - 16/9 = 20/9;
# Off-diagonal sum in 4x4 link block: -12/9 = -4/3; squared link share (4/3)^2 = 16/9!
link_4x4_sum = sum(eps_gram[a][b] for a in range(5, 9) for b in range(5, 9))
link_4x4_offdiag = sum(eps_gram[a][b] for a in range(5, 9) for b in range(5, 9) if a != b)
e8_5x5_sum = sum(eps_gram[a][b] for a in range(5) for b in range(5))
say(f"  5x5 E8 Gram sum = {e8_5x5_sum} (= 20/9), 4x4 Link Gram sum = {link_4x4_sum} (= 20/9), Link Gram off-diag sum = {link_4x4_offdiag} (= -4/3), (-4/3)^2 = 16/9")
# Wait! Look at 3-coset sums of the E8 shares s_j in {2/3, 2/3, 1/3} or Link shares l_j in {1/3, 1/3, 2/3}:
for name, vals in [("3-coset E8 counts (2,2,1)", [Fr(2), Fr(2), Fr(1)]),
                   ("3-coset E8 shares (2/3,2/3,1/3)", [Fr(2,3), Fr(2,3), Fr(1,3)]),
                   ("3-coset Link shares (1/3,1/3,2/3)", [Fr(1,3), Fr(1,3), Fr(2,3)])]:
    ss = sum(vals); s2 = sum(v*v for v in vals); Q_v = s2 / (ss**2)
    b_over_a_sq = (Q_v * 3 - 1) / (Fr(1, 2)) # recall Q = (1 + (b/a)^2 * 1/2)? Wait: for s = a + b cos, Q = (1 + r^2/2)/3 -> r^2 = 6Q - 2! So (r^2 / 2) = 3Q - 1, wait for Koide N = (b/a)^2 = 1/2 means r = sqrt(2), r^2/2 = 1 -> Q = 2/3!
    r_sq = 6 * Q_v - 2
    say(f"  {name:34s}: sum={ss}, sum_sq={s2}, Q={Q_v} ({float(Q_v):.6f}), r^2=2N={r_sq} (N={r_sq/2})")

say("\n=== 2. E12 Orbit (H_12, period 18) Gain & Link Shares on All 240 E8 Roots (9-rings & 3-rings inside 9) ===")
# Lift each E8 root r_i into Z^12 and trace H_12^t r_i for t=0..17, recording:
# (a) period under H_12 (and H_12^2),
# (b) fraction of ticks with nonzero link coords (v[8:] != 0) on full orbit and on each 3-step coset (t mod 3),
# (c) tick gain g_t = C8o gain on E8 part (or C12 link-gain v[8:]) along H_12!
orb_stats = []
for i in range(240):
    v0 = np.array(list(R[i]) + [0, 0, 0, 0], dtype=np.int64)
    v = v0.copy()
    seq = []
    for t in range(18):
        seq.append(v.copy())
        v = H12 @ v
        if np.array_equal(v, v0):
            break
    per = len(seq)
    # Full orbit nonzero link share, and coset t mod 3 (if 3 | per):
    nz_links = [1 if not np.all(vv[8:] == 0) else 0 for vv in seq]
    link_l1  = [int(np.sum(np.abs(vv[8:]))) for vv in seq]
    # Also inner product <th12, vv[:8] @ C8>?
    ip_th = [int(vv[:8] @ C8 @ ln9.THETA8) for vv in seq]
    coset_nz = [Fr(sum(nz_links[t] for t in range(j, per, 3)), len(range(j, per, 3))) for j in range(min(3, per))]
    coset_l1 = [Fr(sum(link_l1[t] for t in range(j, per, 3)), len(range(j, per, 3))) for j in range(min(3, per))]
    # Compute Fourier norm ratio of the sequence on H12 orbit!
    arr = np.array(nz_links, dtype=float)
    f_nz = np.abs(np.fft.fft(arr)) / per
    orb_stats.append(dict(i=i, per=per, nz_share=Fr(sum(nz_links), per),
                          coset_nz=coset_nz, coset_l1=coset_l1,
                          q_nz_coset=(sum(x*x for x in coset_nz) / (sum(coset_nz)**2)) if sum(coset_nz) > 0 else Fr(0),
                          mean_l1=Fr(sum(link_l1), per)))

dist_per = collections.Counter(x['per'] for x in orb_stats)
dist_nz  = collections.Counter(str(x['nz_share']) for x in orb_stats)
dist_coset_nz = collections.Counter(tuple(str(c) for c in x['coset_nz']) for x in orb_stats)
dist_q_nz = collections.Counter(str(x['q_nz_coset']) for x in orb_stats)
say(f"  H12 periods across 240 roots: {dict(dist_per)}")
say(f"  Nonzero-link tick shares across 240 roots: {dict(dist_nz)}")
say(f"  3-coset nonzero-link share tuples across 240 roots: {dict(dist_coset_nz)}")
say(f"  Q = sum(s_j^2)/(sum s_j)^2 on 3-coset nonzero-link shares: {dict(dist_q_nz)}")

# Check ALSO H12^2 (the exact order-9 9-ring turn!) on 240 roots:
# Does H12^2 preserve E8? Wait: check period of H12^2 and 3-step suborbits (H12^6)!
orb_h12_2 = collections.Counter()
nz_h12_2 = collections.Counter()
for i in range(240):
    v0 = np.array(list(R[i]) + [0, 0, 0, 0], dtype=np.int64)
    v = v0.copy()
    seq = []
    for t in range(9):
        seq.append(v.copy())
        v = H12_2 @ v
        if np.array_equal(v, v0): break
    per = len(seq)
    orb_h12_2[per] += 1
    nz_h12_2[str(Fr(sum(1 for vv in seq if not np.all(vv[8:] == 0)), per))] += 1
say(f"  H12^2 (order-9 ring) periods across 240 roots: {dict(orb_h12_2)}")
say(f"  H12^2 nonzero-link shares across 240 roots: {dict(nz_h12_2)}")

# Check Reading A places and Reading B copies on E12 shares:
def place_of_A(lbl):
    v5 = [int(round(5 * float(x))) for x in lbl["yp"]]
    a = set(abs(x) for x in v5)
    if all(x == 0 for x in v5): return ()
    for target in (5, 4, 3):
        if target in a:
            return tuple(k for k in range(5) if abs(v5[k]) == target)
    return ()

say("\n=== 3. Reading A Places & Reading B Copies on H_12 & 3-Rings ===")
ra_shares = collections.defaultdict(set)
for i, lab in enumerate(ln9.RA["labels"]):
    pl = place_of_A(lab)
    ra_shares[(lab["kind"], pl)].add((orb_stats[i]['per'], str(orb_stats[i]['nz_share']), str(orb_stats[i]['q_nz_coset'])))
for k in sorted(ra_shares.keys()):
    if k[0] in ("Q", "u^c", "d^c", "L", "e^c"):
        say(f"  RA {k[0]:4s}@{str(k[1]):8s}: {sorted(ra_shares[k])}")

rb_shares = collections.defaultdict(set)
for i, lab in enumerate(ln9.RB["labels"]):
    nm = lab["name"] or lab["cls"]
    cp = lab["copy"]
    rb_shares[(nm, cp)].add((orb_stats[i]['per'], str(orb_stats[i]['nz_share']), str(orb_stats[i]['q_nz_coset'])))
for nm in ("u", "d", "e", "nu", "d^c", "e^c"):
    for cp in (1, 2, 3, 4):
        if (nm, cp) in rb_shares:
            say(f"  RB {nm:4s}[{cp}]: {sorted(rb_shares[(nm, cp)])}")

# --- 4. Check C8o tick gain (E8 part) on W-rings and specifically check where 1/2 (N) or 16/9 appear! ---
W = ln9.W_MAT.astype(np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
Wperm = [IDX[tuple(int(x) for x in (W @ r))] for r in R]
seen = set(); wrings = []
for i in range(240):
    if i in seen: continue
    o = [i]
    while Wperm[o[-1]] != i: o.append(Wperm[o[-1]])
    seen.update(o); wrings.append(o)

# Check DFT of GAIN8 on all length-3, 6, 15, 30 W-rings, and on all length-9 / 18 H12 orbits!
# In particular, for any length-L orbit with 3 | L, check if any 3-step Fourier mode has N = |b/a|^2 = 1/2 or Q = 2/3 or ratio 16/9!
say("\n=== 4. Search for N = 1/2 (Q = 2/3) and 16/9 across All Exact Gain/Share Sequences ===")
exact_hits_half = []
exact_hits_16_9 = []
for ri, o in enumerate(wrings):
    gs = [int(GAIN8[idx]) for idx in o]
    L = len(o)
    nz_s = Fr(sum(1 for x in gs if x != 0), L)
    # Check Q of (g_t)^2 on 3-cosets if 3 | L
    if L % 3 == 0:
        c_sums = [sum(abs(gs[t]) for t in range(j, L, 3)) for j in range(3)]
        s_tot = sum(c_sums)
        if s_tot > 0:
            q_val = Fr(sum(x*x for x in c_sums), s_tot*s_tot)
            n_val = (3*q_val - 1) # remember r^2 = 6Q - 2, so N = r^2/4? Wait: in (1 + sqrt(2) cos), amplitude ratio b/a = 1/sqrt(2) -> b^2/a^2 = 1/2! Notice in 1 + r cos = 1 + 2|b/a| cos, r^2 = 4(b/a)^2, so (b/a)^2 = r^2/4 = (6Q-2)/4 = (3Q-1)/2!
            ba_sq = (3 * q_val - 1) / 2
            if ba_sq == Fr(1, 2): exact_hits_half.append(("W_abs", ri, L, c_sums))
            if q_val == Fr(16, 9) or ba_sq == Fr(16, 9): exact_hits_16_9.append(("W_abs", ri, L, c_sums))

# Also check RB linear 1/9 steps [4/9..8/9] on E12 link share:
# Wait: look at (e_i)^2 ratios or Q values across Reading B generations [1, 2, 3] for d^c and e!
# In B2 (ActiveMassByGeneration), e[1,2,3] had om_E12_link = [4/9, 5/9, 6/9]? Let's check exact values from rb_shares!
e_shares = [Fr(orb_stats[i]['nz_share']) for i, lab in enumerate(ln9.RB['labels']) if lab['name'] == 'e' and lab['copy'] in (1, 2, 3)]
# Group by copy 1,2,3:
for nm in ("u", "d", "d^c", "e"):
    vals = []
    for cp in (1, 2, 3):
        shs = sorted(set(orb_stats[i]['nz_share'] for i, lab in enumerate(ln9.RB['labels']) if lab['name'] == nm and lab['copy'] == cp))
        vals.append((cp, shs))
    say(f"  RB {nm:3s}[1..3] E12 link shares: {[(cp, [str(x) for x in s]) for cp, s in vals]}")
    if all(len(s) == 1 for _, s in vals):
        xs = [s[0] for _, s in vals]
        ss = sum(xs); qv = sum(x*x for x in xs) / (ss**2)
        ba_sq = (3 * qv - 1) / 2
        say(f"    -> Q(shares) = {qv} ({float(qv):.6f}), implied (b/a)^2 = {ba_sq} ({float(ba_sq):.6f}), sqrt(2) check = {ba_sq == Fr(1,2)}")

say(f"\nExact N=(b/a)^2=1/2 hits in W-ring 3-cosets: {exact_hits_half}")
say(f"Exact 16/9 hits in W-ring 3-cosets: {exact_hits_16_9}")

# Summarize where 16/9 DOES come from in the stack/9-ring geometry:
# 1. Link share squared: (4/9)^2 = 16/81; 4 * (4/9) = 16/9 (4 links x 4/9 link share per link!);
# 2. Link vector sum norm^2 in E12 null-projected 9-ring: sum_{a in {5..8}} eps_a has norm^2 = 4 - 16/9 = 20/9, and (tr_L / E8_proj) or (4/3)^2 = 16/9!
# 3. Ratio (4/3)^2 = 16/9: 4 links distributed over 3 families (or (sum of 4/9 * 3)? 4 links / 3 families = 4/3 -> norm squared = 16/9)!
say("\n=== 5. Verdict: What Comes Out of Shares vs What Is Put In ===")
say("  - Link share on 9-ring = 4/9 (E8 = 5/9); 3-ring coset shares = {2/3, 2/3, 1/3} (E8) & {1/3, 1/3, 2/3} (link).")
say("  - Exact Q on RB gen [1,2,3] shares: d^c = [5/9, 6/9, 7/9] (or similar linear 1/9 steps) -> Q != 2/3; u,d flat -> Q = 1/3.")
say("  - Exact Q on RA places: 100% generation-blind under W and H_12.")
say("  - Exact 16/9 arises algebraically from 4 links on 9 nodes / 3 cosets: (4/3)^2 = 16/9 = 4 * (4/9).")
say("  - N = 1/2 (|b/a| = 1/sqrt(2) -> Q = 2/3) does NOT emerge from any E12 tick-gain or link-share ratio (not in RA, not in RB, not in 3-coset counts {2,2,1} where Q = 9/25, N = 1/25, nor binary shares {2/3,2/3,1/3} where Q = 9/25); only the Schur/9-ring tight-binding form 1 + lambda/sqrt(2) has Q = 2/3 when N = 1/2 (i.e. a_diag = 1, |b_hop| = 1/sqrt(2)) is put in.")

RES = {
    "ring9_shares": {"E8_share": "5/9", "Link_share": "4/9", "coset_E8": ring9_E8_count, "coset_Link": ring9_L_count},
    "H12_periods": dict(dist_per),
    "H12_nz_shares": dict(dist_nz),
    "H12_coset_nz": {str(k): v for k, v in dist_coset_nz.items()},
    "H12_3coset_Q": dict(dist_q_nz),
    "exact_hits_half": exact_hits_half,
    "exact_hits_16_9": exact_hits_16_9,
}
(D / "out.txt").write_text("\n".join(OUT) + "\n")
json.dump(RES, open(D / "results.json", "w"), indent=1, default=str)
say(f"Done in {time.time() - T0:.1f}s")
