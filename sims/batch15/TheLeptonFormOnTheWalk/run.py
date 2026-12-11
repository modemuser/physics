#!/usr/bin/env python3
"""B11 TheLeptonFormOnTheWalk:
Compare spine/lepton-masses.md construction against Reading A {0,1,2} triangle,
compute tick-bit triangle phases over a 30-tick day, and test alpha*omega = 2/9 rules."""
import sys, json, collections, time
sys.dont_write_bytecode = True
ROOT = "<local-path>"
for p in ("sims/batch9", "sims/batch7"):
    sys.path.insert(0, ROOT + "/" + p)
import numpy as np
from fractions import Fraction as Fr
from pathlib import Path
import lib_batch9 as ln9
import lib_hinge as lh

D = Path(__file__).resolve().parent
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
T0 = time.time()

R = np.array(ln9.ROOTS, dtype=np.int64); N = 240
C8 = ln9.C8.astype(np.int64); I8 = np.eye(8, dtype=np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
def rid(v): return IDX.get(tuple(int(x) for x in v))
W = ln9.W_MAT.astype(np.int64)
Wperm = np.array([IDX[tuple(int(v) for v in (W @ r))] for r in R], dtype=np.int64)
th = ln9.THETA8.astype(np.int64)
GAIN = np.array([int((W @ r) @ C8 @ th) for r in R], dtype=np.int64)

ad = np.zeros((248, 248, 248), dtype=np.int64)
for ia, r in enumerate(ln9.ROOTS):
    for (row, col_, val) in lh.ad_root_sparse(tuple(int(x) for x in r)):
        ad[ia, row, col_] = int(val)
for i in range(8):
    ei = I8[i]
    for ib, r in enumerate(R):
        ad[240 + i, ib, ib] = int(r @ C8 @ ei)
K = np.einsum('ikm,jmk->ij', ad, ad, dtype=np.int64)
def T_trilin(a, b, h):
    return int(ad[a, :, b] @ K[:, h]) // 60

LA = ln9.RA['labels']; KIND = [l['kind'] for l in LA]; Qch = [l['Q'] for l in LA]
Y5 = [[int(5 * v) for v in l['yp']] for l in LA]
def involved(v5):
    a = set(abs(x) for x in v5)
    if all(x == 0 for x in v5): return ()
    if 5 in a: return tuple(i for i in range(5) if abs(v5[i]) == 5)
    if 4 in a: return tuple(i for i in range(5) if abs(v5[i]) == 4)
    if 3 in a: return tuple(i for i in range(5) if abs(v5[i]) == 3)
SET = [involved(y) for y in Y5]

# ==============================================================================
# (a) Reading A triple {0,1,2} lepton & singlet matrices vs old-labels triangle
# ==============================================================================
say("=== (a) Operation-by-operation comparison on {0,1,2} in Reading A ===")
ec3 = sorted([r for r in range(N) if KIND[r] == 'e^c' and SET[r] and set(SET[r]) <= {0,1,2}], key=lambda r: SET[r])
Le3 = sorted([r for r in range(N) if KIND[r] == 'L' and Qch[r] == -1 and SET[r] and set(SET[r]) <= {0,1,2}], key=lambda r: SET[r])
h34_L0 = [r for r in range(N) if KIND[r] == 'L' and Qch[r] == 0 and SET[r] == (3,4)][0]
stri_p = {p: rid(-R[s]) if False else None for p in ()}

# Check what joins e^c_0, e^c_1, e^c_2 OR L_{(12),(02),(01)} inside {0,1,2}:
say("e^c on {0,1,2}:", [(r, SET[r], Y5[r]) for r in ec3])
say("L(Q=-1) on {0,1,2}:", [(r, SET[r], Y5[r]) for r in Le3])
# 1. Fixed link {3,4}: e^c_p + L_{qr} + L^0_{34} = 0
M_tree34 = np.zeros((3, 3), dtype=int)
for i, e in enumerate(ec3):
    for j, l in enumerate(Le3):
        h = rid(-(R[e] + R[l]))
        if h == h34_L0:
            M_tree34[i, j] = T_trilin(e, l, h)
say("M_lept(e^c x L via L^0_{34}):\n" + str(M_tree34))

# 2. Singlets s_{ij} (nu^c/singlet on pairs of {0,1,2}) coupling e^c x ebar and L x Lbar:
s_tri = [r for r in range(N) if KIND[r] == 'nu^c/singlet' and SET[r] and set(SET[r]) <= {0,1,2}]
say("Singlets in {0,1,2} (6 directed steps):", [(r, SET[r], Y5[r], int(GAIN[r])) for r in s_tri])

# Wait: e^c_i - e^c_j is a singlet root! Check M_ec[i, j] = sum_s T(e^c_i, -e^c_j, s) for s in oriented triple {0->1, 1->2, 2->0}:
ec_bar = [rid(-R[r]) for r in ec3]
# Check oriented singlets s_cyc = [0->1, 1->2, 2->0]: y5 = [(-5,5,0,0,0), (0,-5,5,0,0), (5,0,-5,0,0)] or opposite!
s_01 = [r for r in s_tri if Y5[r] == [5, -5, 0, 0, 0] or Y5[r] == [-5, 5, 0, 0, 0]]
s_pos = [rid(-R[e] + R[ec3[(i+1)%3]]) for i, e in enumerate(ec3)] # WAIT: e^c_i + (-e^c_j) + s = 0 => s = e^c_j - e^c_i!
say("Differences e^c_{(i+1)%3} - e^c_i (in R?):", [(rid(R[ec3[(i+1)%3]] - R[ec3[i]]), KIND[rid(R[ec3[(i+1)%3]] - R[ec3[i]])], Y5[rid(R[ec3[(i+1)%3]] - R[ec3[i]])]) for i in range(3)])
s_cyc = [rid(R[ec3[(i+1)%3]] - R[ec3[i]]) for i in range(3)] # Wait: check e^c_i - e^c_{(i+1)%3}
# Build M_ec_cyc for unit singlets on the oriented 3-cycle vs anti-oriented -s_cyc!
def mat_ec(vevs):
    M = np.zeros((3, 3), dtype=complex)
    for i, a in enumerate(ec3):
        for j, b in enumerate(ec_bar):
            h = rid(-(R[a] + R[b]))
            if h is not None and h in vevs:
                M[i, j] += vevs[h] * T_trilin(a, b, h)
    return M

M_tri_pos = mat_ec({s: 1.0 for s in s_cyc})
M_tri_neg = mat_ec({int(rid(-R[s])): 1.0 for s in s_cyc})
M_tri_both = mat_ec({s: 1.0 for s in s_tri})
say("e^c x ebar via oriented s_cyc (+1 on 0->1->2->0):\n" + str(np.real(M_tri_pos)))
say("e^c x ebar via anti-oriented -s_cyc:\n" + str(np.real(M_tri_neg)))
say("e^c x ebar via all 6 s_tri (Hermitian iff i*(...), with uniform +1):\n" + str(np.real(M_tri_both)))
# Note skew M_tri_both! Rephase e_1 -> -e_1 or similar, check eigenvalues of i * M_tri_both (or M_tri_both):
evals_both = np.linalg.eigvals(M_tri_both)
say("eigvals(M_tri_both):", np.round(evals_both, 6).tolist())
# Compare 1 (via L^0_{34}) + (alpha * M_tri_both) on e^c x L (acting on L->e^c vector space):
# Notice M_tree34^T @ M_tri_both couples L -> ebar -> e^c -> L? Wait: in (e^c, ebar), 1*M_tree34 + lam*M_tri acts between 2-step e^c->L(via 34) + e^c->ebar(via s)?
# Check sv of M_tree34 + c * (M_tri_both): sv = [1, sqrt(1+3c^2), sqrt(1+3c^2)] -> NOT Koide Q=2/3!

# Check L_i - L_j steps too:
Le_bar = [rid(-R[r]) for r in Le3]
say("Differences L_{(i+1)%3} - L_i:", [(rid(R[Le3[(i+1)%3]] - R[Le3[i]]), KIND[rid(R[Le3[(i+1)%3]] - R[Le3[i]])]) for i in range(3)])

# ==============================================================================
# (b) Tick-bit phases round the triangle & the (1/3, 2/3) alpha*omega = 2/9 rule
# ==============================================================================
say("\n=== (b) Tick-bit phases round the triangle over a 30-tick day ===")
# Compute g(W^t s) for each oriented edge s_cyc = [0->1, 1->2, 2->0] over t = 0..29!
s_edges = [rid(R[ec3[(i+1)%3]] - R[ec3[i]]) for i in range(3)] # 3 oriented steps closing 0->1->2->0
loop_g_per_tick = []
edge_seqs = [[], [], []]
cur = list(s_edges)
for t in range(30):
    gs = [int(GAIN[r]) for r in cur]
    for ei in range(3): edge_seqs[ei].append(gs[ei])
    loop_g_per_tick.append(sum(gs))
    cur = [int(Wperm[r]) for r in cur]
say("Oriented singlet cycle 0->1->2->0 sum of bits per tick (all 30 ticks):", loop_g_per_tick)
say("Sum s01 + s12 + s20 as 8-vectors (must be 0):", (R[s_edges[0]] + R[s_edges[1]] + R[s_edges[2]]).tolist())
for ei, (s, seq) in enumerate(zip(s_edges, edge_seqs)):
    say(f"  edge {ei} root {s:3d} {Y5[s]}: day_sum={sum(seq):+d}, seq[:15]={seq[:15]}")

# Also check Lbar_{01}, Lbar_{12}, Lbar_{02} (the 3 neutral triangle Higgs roots!) over a 30-tick day:
htri_Lbar0 = sorted([r for r in range(N) if KIND[r]=='Lbar' and Qch[r]==0 and SET[r] and set(SET[r])<={0,1,2}], key=lambda r: SET[r])
say("\nNeutral triangle Higgs Lbar^0 on {01, 02, 12}:")
for r in htri_Lbar0:
    seq = []; rc = r
    for t in range(30): seq.append(int(GAIN[rc])); rc = int(Wperm[rc])
    say(f"  root {r:3d} {SET[r]}: day_sum={sum(seq):+d}, n_zero={seq.count(0)}/30, seq[:15]={seq[:15]}")

# What about undirected/oriented Peierls phase round a spatial triangle walk with distinct link vectors theta_j = q . dx_j?
# On the walk, a closed loop of 3 steps dx_0 + dx_1 + dx_2 = 0 carrying bit g_j has phase:
# Phi(t, q) = sum_{j=0}^2 g(W^t s_j) * (q . dx_j) (strictly LINEAR IN q = momentum-dependent!)
# Check with tetrahedral cube links dx_j (from B6/B7: e_0=(1,1,1)/2, e_1=(1,-1,-1)/2, e_2=(-1,1,-1)/2 — NOT closed: sum = (1,1,-1)/2! Or closed triangle edge differences d_j = e_{(j+1)%3} - e_j):
e_tet = np.array([[1,1,1],[1,-1,-1],[-1,1,-1]]) / 2.0
say("Wait: on a closed spatial loop dx_0+dx_1+dx_2=0, Phi(t, q) = g0(t)*(q.dx0) + g1(t)*(q.dx1) + g2(t)*(q.dx2):")
say("  At t=0, g = [g0, g1, g2] =", [int(GAIN[s]) for s in s_edges], "with sum =", sum(int(GAIN[s]) for s in s_edges))
# Since s_0 + s_1 + s_2 = 0, g_2 = -(g_0 + g_1), so Phi(t, q) = q . (g_0 (dx_0 - dx_2) + g_1 (dx_1 - dx_2)):
# at q = 0 it vanishes (0); at q != 0 it depends continuously on q (NOT a quantized multiple of 2pi/3 or pi/6)!
# Wait: what if theta_j is constant theta_0 (uniform potential along all 3 links)?
# For oriented closed s_edges: Phi(t) = theta_0 * sum g = 0 identically!
# What if Lbar_{01} + Lbar_{12} + Lbar_{02} (same orientation of all 3 pairs in {0,1,2}) with uniform theta_0?
htri_sum_vec = R[htri_Lbar0[0]] + R[htri_Lbar0[1]] + R[htri_Lbar0[2]]
htri_g_sums = []
cur_h = list(htri_Lbar0)
for t in range(30):
    htri_g_sums.append(sum(int(GAIN[r]) for r in cur_h))
    cur_h = [int(Wperm[r]) for r in cur_h]
say("Sum of bits g(W^t Lbar01) + g(W^t Lbar02) + g(W^t Lbar12) per tick (0..14):", htri_g_sums[:15], "30-tick sum:", sum(htri_g_sums))

# Now test the (1/3, 2/3) ring-of-three observer-angle rule:
say("\n=== Test: 'alpha * omega = 2/9 per tick' on a Z_3 ring with shares (1/3, 2/3) ===")
# Rule (explicitly put in):
# R1: Three states on a cycle (0 -> 1 -> 2 -> 0) step by one edge per tick.
# R2: At each tick, two states share one property and one shares the complement: (alpha, omega) = (1/3, 2/3), so alpha*omega = 2/9 rad per tick.
# Wait: compare three natural accumulations over 1 edge step / 3-tick turn / 30-tick day:
# (a) 1 edge = 1 tick: edge phase delta_edge = 2/9 rad -> H_{ij}(delta = 2/9) summed over triangle -> exact Koide Q = 2/3, eigenvalues 1 + sqrt(2) cos(2/9 + 2 pi n/3), m = sigma^2 -> ratios 206.77, 16.818!
# (b) Over a full 3-tick turn of the Z_3 ring: phase_3 = 3 * (2/9) = 2/3 rad.
# (c) Over a 30-tick day (10 turns of Z_3): phase_30 = 30 * (2/9) = 20/3 rad = 6.666667 rad (= 0.383482 rad mod 2*pi).
for label, ph in [("1 tick (= 2/9 rad)", 2/9), ("3-tick Z3 turn (= 2/3 rad)", 2/3), ("10-tick subring (= 20/9 rad)", 20/9), ("30-tick day (= 20/3 rad)", 20/3)]:
    sigs = sorted([1.0 + np.sqrt(2)*np.cos(ph + 2*np.pi*k/3) for k in range(3)])
    ms = sorted([s**2 for s in sigs])
    Qval = sum(ms) / sum(np.sqrt(m) for m in ms)**2
    say(f"  {label:30s}: phi={ph:.6f} (mod 2pi={ph%(2*np.pi):.6f}), sigma={[round(float(x),6) for x in sigs]}, m_ratios=[{ms[1]/ms[0]:.3f}, {ms[2]/ms[1]:.3f}], Q={Qval:.6f}")

# Check exact Koide Q = (sum m) / (sum |sigma|)^2 vs positivity window |delta| <= pi/12 = 0.261799:
say(f"Positivity window |delta| <= pi/12 = {np.pi/12:.6f} rad: 2/9 = {2/9:.6f} is INSIDE [-pi/12, pi/12]; 2/3 and 20/3 mod 2pi = {20/3 % (2*np.pi):.6f} are OUTSIDE (negative sigma flips Q)!")

RES["M_tree34"] = M_tree34.tolist()
RES["M_tri_pos"] = np.real(M_tri_pos).tolist()
RES["M_tri_both"] = np.real(M_tri_both).tolist()
RES["loop_g_per_tick"] = loop_g_per_tick
RES["htri_g_sums_30"] = htri_g_sums
json.dump(RES, open(D / "results.json", "w"), indent=1, default=str)
(D / "out.txt").write_text("\n".join(OUT) + "\n")
say(f"Done in {time.time()-T0:.1f}s")
