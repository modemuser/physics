#!/usr/bin/env python3
"""B12 TheExcludedFourth:
Test within-day line-basis and multiplicity quantities at windows k = 11, 20, 28, 35
(the three within-day return windows 1+10=11, +9=20, +8=28 plus the excluded fourth +7=35 > 30):
1. Coxeter Vandermonde / Gram V_k = det(G_k) / (3^4 5^6) and duality det(30 I_8 +- M_r) for k = 1..60.
2. Exact decomposition at k = 11, 20, 28, 35 into:
   - distinct unsigned line-bases (mod Z/15 = K_{3,5} spanning trees, saturating at k=15),
   - distinct signed 8-bases in Z/30 (saturating at k=30),
   - multiset / multiplicity-weighted 8-bases (2^r Cauchy-Binet weight on repeated ticks 0..k-31),
   - tick's count S_k = det(C G_k) on the ring of 30 (and Reading A vs B interpretation).
3. Compare V_35/V_28 and S_35/S_28 against lepton & excluded-4th neutrino ratios (cached pdg_raw.json).
"""
import sys, json, itertools, math, time, collections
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

# --- 1. Exact Coxeter E8 matrix T_8 & orbit (period 30), plus units E of Z/30 ---
C8 = ln9.C8.astype(np.int64)
I8 = np.eye(8, dtype=np.int64)
W = ln9.W_MAT.astype(np.int64)
assert np.array_equal(np.linalg.matrix_power(W, 30), I8)

# Note from CRY-1200 / run 1884: units of Z/30: E = {1, 7, 11, 13, 17, 19, 23, 29}
UNITS = [1, 7, 11, 13, 17, 19, 23, 29]
zeta = np.exp(2j * np.pi / 30.0)
# 30 vectors v_j in C^8 (v_{j+15} = -v_j):
V30 = np.array([[zeta ** (e * j) for e in UNITS] for j in range(30)], dtype=complex) # (30, 8)
# Exact norm constant 3^4 * 5^6 = 1265625:
NORM = (3 ** 4) * (5 ** 6)

def gram_V_window(k):
    """Exact Gram matrix M_k = sum_{j=0}^{k-1} v_j^H v_j (or det M_k / NORM)."""
    # Period 30 wrap: multiplicity mult[j % 30]
    mult = [0] * 30
    for t in range(k):
        mult[t % 30] += 1
    M = np.zeros((8, 8), dtype=complex)
    for r in range(30):
        if mult[r]:
            M += mult[r] * np.outer(np.conj(V30[r]), V30[r])
    detM = float(np.real(np.linalg.det(M)))
    Vk = int(round(detM / NORM))
    assert abs(detM / NORM - Vk) < 1e-4, f"non-int V_{k}: {detM / NORM}"
    return Vk, M, mult

# Also build distinct-subset (mult = min(mult, 1) on Z/30) and distinct-line (mod Z/15) basis counts!
def k35_tree_basis_count(k):
    """Count exact K_{3,5} spanning-tree bases (distinct mod 15, signed mod 30, multiset in 0..k-1)."""
    # Map each tick t in 0..k-1 into cell c = t % 15 (mod 3, mod 5), splitting sign s = (t // 15) % 2!
    # Wait: if t >= 30, t mod 30 repeats with same sign as (t % 30)!
    # Let's track for each c in 0..14: n_plus[c] = count of ticks with (t%30 == c), n_minus[c] = count with (t%30 == c+15)!
    n_p = [0] * 15; n_m = [0] * 15
    for t in range(k):
        r = t % 30
        if r < 15: n_p[r] += 1
        else: n_m[r - 15] += 1
    # A spanning tree of K_{3,5} omits 7 cells and keeps 8 cells J_15!
    # Precompute all 2025 valid 8-subsets J_15 of Z/15:
    # A cell c in 0..14 corresponds to edge (c % 3, c % 5) in K_{3,5}!
    valid_J15 = []
    edges = [(c % 3, 3 + (c % 5)) for c in range(15)]
    for comb in itertools.combinations(range(15), 8):
        missing = [c for c in range(15) if c not in comb]
        # Check if `missing` (7 edges on 8 vertices 0..7) is connected (spanning tree):
        parent = list(range(8))
        def find(x):
            while parent[x] != x: parent[x] = parent[parent[x]]; x = parent[x]
            return x
        cyc = False
        for c in missing:
            u, v = edges[c]
            ru, rv = find(u), find(v)
            if ru == rv: cyc = True; break
            parent[ru] = rv
        if not cyc:
            valid_J15.append(comb)
    assert len(valid_J15) == 2025
    # Now evaluate three distinct basis counts:
    # (A) Distinct unsigned lines (each cell c counts once if n_p[c] + n_m[c] > 0 -> max 2025 at k=15!)
    # (B) Distinct signed bases (each cell c can take + and/or - distinct mod 30: factor (min(n_p[c],1) + min(n_m[c],1)))
    # (C) Multiset Cauchy-Binet count sum_{J_15} prod_{c in J_15} (n_p[c] + n_m[c]) (matches det(M_k)/NORM!)
    # (D) Weighted squared-multiplicity sum_{J_15} prod_{c in J_15} (n_p[c]^2 + n_m[c]^2)? Wait: Cauchy-Binet on X^H X has rows replicated n_p[c] times, so picking 1 row from n_p[c] identical rows + picking 1 from n_m[c] identical rows -> factor (n_p[c] + n_m[c]) per cell! Wait: check equality with Vk!
    cnt_line = 0; cnt_signed = 0; cnt_multi = 0; cnt_same_sign_only = 0
    for J in valid_J15:
        p_line = 1; p_sgn = 1; p_mult = 1
        for c in J:
            has_l = 1 if (n_p[c] + n_m[c] > 0) else 0
            has_s = (1 if n_p[c] > 0 else 0) + (1 if n_m[c] > 0 else 0)
            p_line *= has_l
            p_sgn  *= has_s
            p_mult *= (n_p[c] + n_m[c])
        cnt_line   += p_line
        cnt_signed += p_sgn
        cnt_multi  += p_mult
    return cnt_line, cnt_signed, cnt_multi

# --- 2. Tick's Count S_k = det(C8 * G_k) on the 30-ring of Q/Qbar ---
R = np.array(ln9.ROOTS, dtype=np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
Wperm = [IDX[tuple(int(x) for x in (W @ r))] for r in R]
seen = set(); rings = []
for i in range(240):
    if i in seen: continue
    o = [i]
    while Wperm[o[-1]] != i: o.append(Wperm[o[-1]])
    seen.update(o); rings.append(o)
r30 = [r for r in rings if len(r) == 30][0]
R30 = np.array([R[idx] for idx in r30], dtype=np.int64) # (30, 8)

def Sk_tick(k):
    G = np.zeros((8, 8), dtype=np.int64)
    for t in range(k):
        v = R30[t % 30]
        G += np.outer(v, v)
    return int(round(np.linalg.det((C8 @ G).astype(float))))

say("=== 1. Line-Basis, Multiplicity, and Determinant Counts at Windows k = 1..40 (focus 11, 20, 28, 30, 35) ===")
RES["windows"] = {}
for k in [8, 10, 11, 14, 15, 16, 19, 20, 25, 28, 30, 31, 35, 40]:
    Vk, Mk, mult = gram_V_window(k)
    cl, cs, cm = k35_tree_basis_count(k)
    assert Vk == cm, f"Mismatch Vk={Vk} vs K35 multi={cm} at k={k}"
    sk = Sk_tick(k)
    max_mult_signed = max(mult)
    # unsigned multiplicity on Z/15:
    mult15 = [mult[j] + mult[j + 15] for j in range(15)]
    max_mult_unsigned = max(mult15)
    n_doubled_signed = sum(1 for m in mult if m >= 2)
    row = dict(k=k, V_multi=Vk, V_signed_set=cs, V_unsigned_line=cl, S_k=sk,
               max_mult_signed=max_mult_signed, max_mult_unsigned=max_mult_unsigned,
               n_doubled_signed=n_doubled_signed)
    RES["windows"][str(k)] = row
    say(f"  k={k:2d} | V_multi={Vk:10d} V_sgn={cs:7d} V_line={cl:5d} | S_k={sk:12d} | max_m(sgn/line)={max_mult_signed}/{max_mult_unsigned}, doubled_mod30={n_doubled_signed}")

# Check exact duality V_35 = det(30 I_8 + M_5) / NORM vs V_25 = det(30 I_8 - M_5) / NORM!
_, M5, _ = gram_V_window(5)
v35_dual = int(round(np.real(np.linalg.det(30 * np.eye(8) + M5)) / NORM))
v25_dual = int(round(np.real(np.linalg.det(30 * np.eye(8) - M5)) / NORM))
say(f"\nExact duality identity at 30 +/- 5: V_35 = det(30 I + M5)/NORM = {v35_dual} (matches {RES['windows']['35']['V_multi']}), V_25 = {v25_dual}")
say(f"Eigenvalues of M_5 (5-tick Gram on units): {np.round(np.sort(np.linalg.eigvalsh(M5)), 6).tolist()}")
say(f"Eigenvalues of M_35 = 30I + M5          : {np.round(np.sort(np.linalg.eigvalsh(30*np.eye(8) + M5)), 6).tolist()}")

# --- 2. Window Ratios & Comparison with PDG Lepton Masses + LEP N_nu=3 Bound ---
pdg = json.load(open(ROOT + "/sims/run1877/pdg_raw.json"))
me  = float(json.loads(pdg["S003M"])["pdg_values"][0]["value"])
mmu = float(json.loads(pdg["S004M"])["pdg_values"][0]["value"])
mtau= float(json.loads(pdg["S035M"])["pdg_values"][0]["value"])
r_mu_e   = mmu / me
r_tau_mu = mtau / mmu
# LEP Z-width lower limit on stable sequential 4th-gen neutrino: M_nu4 > M_Z/2 ~ 45.59 GeV = 45590 MeV -> ratio m4 / mtau > 45590 / 1776.93 = 25.657!
mz_half_MeV = 91187.6 / 2.0
min_r_4_tau = mz_half_MeV / mtau

say("\n=== 2. Step Ratios across Windows 11 -> 20 -> 28 -> 35 vs PDG & Fourth-Gen Limit ===")
w11, w20, w28, w30, w35 = (RES["windows"][str(k)] for k in (11, 20, 28, 30, 35))
for metric in ("V_multi", "V_signed_set", "V_unsigned_line", "S_k"):
    r21 = w20[metric] / w11[metric]
    r32 = w28[metric] / w20[metric]
    r43 = w35[metric] / w28[metric]
    r35_30 = w35[metric] / w30[metric]
    say(f"  {metric:16s}: 20/11={r21:9.4f} (PDG {r_mu_e:.3f}), 28/20={r32:8.4f} (PDG {r_tau_mu:.3f}), 35/28={r43:8.4f} (35/30={r35_30:.4f}; min 4th/tau > {min_r_4_tau:.2f})")

# --- 3. Multiplicity of Line-Pairs & 8-Basis Spanning Weights (and Reading A/B label counts in [0..k-1]) ---
say("\n=== 3. Reading A & B Label Multiplicity vs Lattice Repetition at k = 11, 20, 28, 35 ===")
# Check on the Q/Qbar 30-ring R30 how RA (Q) and RB names distribute across windows 11, 20, 28, 35!
RA_labs = ln9.RA["labels"]
RB_labs = ln9.RB["labels"]
for k in (11, 20, 28, 35):
    ra_kinds = collections.Counter(RA_labs[r30[t % 30]]["kind"] for t in range(k))
    rb_copies = collections.Counter((RB_labs[r30[t % 30]]["name"], RB_labs[r30[t % 30]]["copy"]) for t in range(k))
    distinct_roots = len(set(r30[t % 30] for t in range(k)))
    distinct_lines = len(set(min(r30[t % 30], IDX[tuple(-int(x) for x in R[r30[t % 30]])]) for t in range(k)))
    say(f"  k={k:2d}: distinct_roots={distinct_roots:2d}, distinct_lines={distinct_lines:2d} | RA={dict(ra_kinds)} | RB_distinct={len(rb_copies)}")

# Check ALSO: what does K_{3,5} missing-tree multiset count give at k=35 if we weight by distinct vs binomial?
# Note at k=35: 5 cells of Z/15 have n_p = 2, n_m = 1 (total 3 ticks in 0..34!), 10 cells have n_p = 1, n_m = 1 (total 2 ticks in 0..34!).
# So ANY 8-subset J_15 picks r cells from {0..4} (weight 3^r) and (8-r) cells from {5..14} (weight 2^{8-r}), giving 2^8 * (3/2)^r!
say("\n=== 4. Exact Weight Structure of k=35 on K_{3,5} ===")
say("  For k <= 30: every cell in Z/15 has multiplicity <= 2 (at most one + and one -), max weight per basis = 2^8 = 256.")
say("  For k = 35 = 30 + 5: ticks 0..4 repeat mod 30, giving 5 cells with multiplicity (n_+, n_-) = (2, 1) -> weight 3 instead of 2!")
say(f"  Consequence: V_35 = {w35['V_multi']} collapses V_35 / V_28 = {w35['V_multi']/w28['V_multi']:.4f} (V_signed_set saturates at 518400 -> 1.8633x, V_unsigned_line saturates at k=15 -> 1.0000x).")
say(f"  Meanwhile N_nu < 3.01 requires M_4 > M_Z/2 (~45.59 GeV -> M_4/m_tau > {min_r_4_tau:.2f}), which neither V_multi ({w35['V_multi']/w28['V_multi']:.2f}x), V_signed_set ({w35['V_signed_set']/w28['V_signed_set']:.2f}x), V_line (1.00x), nor S_k ({w35['S_k']/w28['S_k']:.2f}x) comes close to!")

RES["ratios"] = {
    "pdg_mu_e": r_mu_e, "pdg_tau_mu": r_tau_mu, "min_4th_tau_LEP": min_r_4_tau,
    "V_multi_35_28": w35["V_multi"] / w28["V_multi"],
    "V_signed_35_28": w35["V_signed_set"] / w28["V_signed_set"],
    "S_35_28": w35["S_k"] / w28["S_k"],
}
(D / "out.txt").write_text("\n".join(OUT) + "\n")
json.dump(RES, open(D / "results.json", "w"), indent=1, default=str)
say(f"Done in {time.time() - T0:.2f}s")
