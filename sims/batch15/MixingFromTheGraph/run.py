#!/usr/bin/env python3
"""B9 MixingFromTheGraph: complementary rule mixing matrix U_u^dagger U_d
with M_up from triangle links {0,1,2} and M_down from fixed link {3,4}."""
import sys, json, time
sys.dont_write_bytecode = True
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/batch9")
sys.path.insert(0, ROOT + "/sims/batch7")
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
C = ln9.C8.astype(np.int64); I8 = np.eye(8, dtype=np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
def rid(v): return IDX.get(tuple(int(x) for x in v))

ad = np.zeros((248, 248, 248), dtype=np.int64)
for ia, r in enumerate(ln9.ROOTS):
    for (row, col_, val) in lh.ad_root_sparse(tuple(int(x) for x in r)):
        ad[ia, row, col_] = int(val)
for i in range(8):
    ei = I8[i]
    for ib, r in enumerate(R):
        ad[240 + i, ib, ib] = int(r @ C @ ei)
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

MAT_A = [i for i in range(N) if KIND[i] in ('Q', 'u^c', 'd^c', 'L', 'e^c')]
TRIPLE45 = [i for i in MAT_A if SET[i] and set(SET[i]) <= {0, 1, 2}]
HIGGS_A = [i for i in range(N) if KIND[i] in ('L', 'Lbar')]

# Organise per colour triplet for Q(2/3), Q(-1/3), u^c, d^c:
COL_Q = sorted(set(LA[r]['col'] for r in TRIPLE45 if KIND[r] == 'Q'))
say("Q colours in TRIPLE45:", COL_Q)
# Pick one colour (and verify all 3 colours give identical matrices up to overall phase/sign):
def pick_triplet(col):
    Qu = sorted([r for r in TRIPLE45 if KIND[r]=='Q' and Qch[r]==Fr(2,3) and LA[r]['col']==col], key=lambda r: SET[r])
    Qd = sorted([r for r in TRIPLE45 if KIND[r]=='Q' and Qch[r]==Fr(-1,3) and LA[r]['col']==col], key=lambda r: SET[r])
    uc = sorted([r for r in TRIPLE45 if KIND[r]=='u^c' and LA[r]['col']==col+'b'], key=lambda r: SET[r])
    dc = sorted([r for r in TRIPLE45 if KIND[r]=='d^c' and LA[r]['col']==col+'b'], key=lambda r: SET[r])
    return Qu, Qd, uc, dc

# Wait: check exact col labels on u^c, d^c vs Q!
for k in ('Q', 'u^c', 'd^c'):
    say(k, "cols:", sorted(set(LA[r]['col'] for r in TRIPLE45 if KIND[r]==k)))

# Better: group by conjugate root / SU(3) or check all nonzero couplings between Qu and uc across colours:
h34_L0 = [i for i in HIGGS_A if SET[i] == (3, 4) and Qch[i] == 0 and KIND[i] == 'L'][0]
h34_Lbar0 = [i for i in HIGGS_A if SET[i] == (3, 4) and Qch[i] == 0 and KIND[i] == 'Lbar'][0]
htri_Lbar0 = sorted([i for i in HIGGS_A if set(SET[i]) <= {0,1,2} and Qch[i] == 0 and KIND[i] == 'Lbar'], key=lambda r: SET[r])
htri_L0 = sorted([i for i in HIGGS_A if set(SET[i]) <= {0,1,2} and Qch[i] == 0 and KIND[i] == 'L'], key=lambda r: SET[r])
say("h34_L0:", h34_L0, SET[h34_L0], "h34_Lbar0:", h34_Lbar0, SET[h34_Lbar0])
say("htri_Lbar0:", [(i, SET[i]) for i in htri_Lbar0])
say("htri_L0:", [(i, SET[i]) for i in htri_L0])

# Map each place p in {0,1,2} of Q_u to its SU(2) partner Q_d (diff = W-boson root? Check identical yp!)
Qu_all = [r for r in TRIPLE45 if KIND[r]=='Q' and Qch[r]==Fr(2,3)]
Qd_all = [r for r in TRIPLE45 if KIND[r]=='Q' and Qch[r]==Fr(-1,3)]
uc_all = [r for r in TRIPLE45 if KIND[r]=='u^c']
dc_all = [r for r in TRIPLE45 if KIND[r]=='d^c']

# Find the 3 SU(2) colours by checking which Qu and Qd share identical Y5 vector (weak partner):
pairs_weak = []
for qu in Qu_all:
    qds = [qd for qd in Qd_all if Y5[qd] == Y5[qu] and rid(R[qu]-R[qd]) is not None]
    pairs_weak.append((qu, qds))
say("Weak doublets Q_u <-> Q_d check:", [(SET[q], [SET[d] for d in ds], len(ds)) for q, ds in pairs_weak[:4]])
# Match weak doublet colour classes by pairing Q_u[i] - Q_d[j] == W^+ root!
w_roots = set(i for i in range(N) if KIND[i] in ('W+', 'W-'))
say("Unique roots R[qu]-R[qd] in range(N):", sorted(set(rid(R[qu]-R[qd]) for qu in Qu_all for qd in Qd_all if rid(R[qu]-R[qd]) is not None)))
# Group by connected components in colour (using R[qu0]-R[qup] as gluon or just grouping Qu by gluons!):
# Even simpler: two Qu states with different places (0),(1),(2) couple to common u^c if same colour!
Qu_by_c = []
used = set()
for q0 in sorted([q for q in Qu_all if SET[q]==(0,)]):
    # Find u^c states it couples to via htri_Lbar0, then iterate one step to get all 3 Q_u and all 3 u^c in that colour
    ucs0 = [u for u in uc_all for h in htri_Lbar0 if rid(-(R[q0]+R[u])) == h]
    q_comp = sorted(set(q for q in Qu_all for u in ucs0 for h in htri_Lbar0 if rid(-(R[q]+R[u])) == h) | {q0}, key=lambda r: SET[r])
    ucs = sorted(set(u for u in uc_all for q in q_comp for h in htri_Lbar0 if rid(-(R[q]+R[u])) == h), key=lambda r: SET[r])
    assert len(q_comp) == 3 and len(ucs) == 3, (len(q_comp), len(ucs))
    # Matching Qd connected to q_comp by common W^+ (same W^+ root for all 3 places):
    wpos_list = [rid(R[q0]-R[qd]) for qd in Qd_all if rid(R[q0]-R[qd]) is not None]
    wpos = wpos_list[0]
    qd_comp = [rid(R[q] - R[wpos]) for q in q_comp]
    dc_comp = [rid(-(R[qd] + R[h34_L0])) for qd in qd_comp]
    Qu_by_c.append((q_comp, ucs, qd_comp, dc_comp, wpos))

say(f"\nFound {len(Qu_by_c)} aligned colour triplets:")
for ci, (qu, uc, qd, dc, wp) in enumerate(Qu_by_c):
    say(f"  Col {ci}: W+={wp}, Q_u={[(r, SET[r]) for r in qu]}, u^c={[(r, SET[r]) for r in uc]}, Q_d={[(r, SET[r]) for r in qd]}, d^c={[(r, SET[r]) for r in dc]}")

# Construct exact 3x3 M_up(v_tri) and M_down(v_34) in the aligned weak-doublet basis p in (0, 1, 2)
def build_M(rows, cols, vevs):
    M = np.zeros((len(rows), len(cols)), dtype=complex)
    for ir, r in enumerate(rows):
        for ic, c in enumerate(cols):
            h = rid(-(R[r] + R[c]))
            if h is not None and h in vevs:
                M[ir, ic] += vevs[h] * T_trilin(r, c, h)
    return M

qu0, uc0, qd0, dc0, _ = Qu_by_c[0]
# Check if all 3 colours give identical M_up and M_down up to global sign/phase
for ci, (qu, uc, qd, dc, _) in enumerate(Qu_by_c):
    Mu = build_M(qu, uc, {h: 1.0 for h in htri_Lbar0})
    Md = build_M(qd, dc, {h34_L0: 1.0})
    say(f"\nColour {ci} equal-strength matrices (rows=Q_{0,1,2}, cols=(0,1,2) / dc(12,02,01)):")
    say("  M_up (htri_Lbar0 = [1,1,1]):\n" + str(np.real(Mu)))
    say("  M_down (h34_L0 = 1):\n" + str(np.real(Md)))

# Check full 3x3 PDG mixing angles from U_u^\dagger U_d
def pdg_angles(V):
    """Extract standard PDG (theta12, theta23, theta13, delta_CP, J) from |V| assuming row=u, col=d."""
    # Rephase V or compute directly from magnitudes & Jarlskog:
    s13 = min(1.0, abs(V[0, 2]))
    c13 = np.sqrt(max(0.0, 1.0 - s13**2))
    th13 = np.degrees(np.arcsin(s13))
    if c13 > 1e-12:
        s12 = min(1.0, abs(V[0, 1]) / c13)
        s23 = min(1.0, abs(V[1, 2]) / c13)
    else:
        s12 = 0.0; s23 = 0.0
    th12 = np.degrees(np.arcsin(s12))
    th23 = np.degrees(np.arcsin(s23))
    J = float(np.imag(V[0, 0] * V[1, 1] * np.conj(V[0, 1]) * np.conj(V[1, 0])))
    denom = c13**2 * s13 * s12 * np.sqrt(max(0, 1-s12**2)) * s23 * np.sqrt(max(0, 1-s23**2))
    sind = J / denom if denom > 1e-12 else 0.0
    return dict(th12_deg=round(float(th12), 4), th23_deg=round(float(th23), 4),
                th13_deg=round(float(th13), 4), J=round(J, 6), sin_delta=round(float(np.clip(sind, -1, 1)), 4),
                absV=np.round(np.abs(V), 6).tolist())

# Detailed structural analysis of M_up(a, b, c) where a=v_12, b=v_02, c=v_01:
say("\n=== Structure of M_up(v_12, v_02, v_01) for htri_Lbar0 ===")
for idx_h, h in enumerate(htri_Lbar0):
    M_h = build_M(qu0, uc0, {h: 1.0})
    say(f"  h = Lbar^{SET[h]}:\n{np.real(M_h)}")

# Test equal strength real, equal strength complex phase, and 1st-order unequal strengths
cases = [
    ("equal_real (1,1,1)", [1.0, 1.0, 1.0]),
    ("equal_phase (1, e^{i*pi/3}, e^{2i*pi/3})", [1.0, np.exp(1j*np.pi/3), np.exp(2j*np.pi/3)]),
    ("equal_circulant_i (1, i, -1)", [1.0, 1j, -1.0]),
    ("unequal_real (1+0.01, 1, 1-0.01)", [1.01, 1.0, 0.99]),
    ("unequal_real_2 (1.03, 1.01, 0.97)", [1.03, 1.01, 0.97]),
    ("unequal_complex (1+0.02i, 1-0.01, 1+0.03*exp(0.7j))", [1+0.02j, 0.99, 1+0.03*np.exp(0.7j)]),
    ("hierarchical (0.01, 0.1, 1.0)", [0.01, 0.1, 1.0]),
]

# Remember: in M_up(a,b,c), order of htri_Lbar0 is (0,1), (0,2), (1,2).
RES["cases"] = {}
for cname, vals in cases:
    vdict = {h: val for h, val in zip(htri_Lbar0, vals)}
    Mu = build_M(qu0, uc0, vdict)
    Md = build_M(qd0, dc0, {h34_L0: 1.0})
    # H_u = Mu @ Mu^dagger, H_d = Md @ Md^dagger
    Hu = Mu @ Mu.conj().T
    Hd = Md @ Md.conj().T
    eu, Uu = np.linalg.eigh(Hu)
    ed, Ud = np.linalg.eigh(Hd)
    # Check Ud: Hd = I_3! Wait: if Hd = I_3, what is Ud? In canonical d-basis, Ud = np.diag([sign]), wait:
    # check Md itself! If Md = diag(eps_0, eps_1, eps_2), canonical basis uses U_d = I_3!
    # Also test what happens if Md has slight off-diagonal symmetry breaking from cross Higgs!
    V_canon = Uu.conj().T @ np.eye(3) # since U_d = I_3 in canonical Q_0, Q_1, Q_2 = d^c_{12}, d^c_{02}, d^c_{01} ordering!
    # Also permute zero mode to top or bottom: np.linalg.eigh puts ascending [0, m^2, m^2].
    say(f"\n--- {cname} ---")
    say("  sv(M_up) =", [round(float(np.sqrt(max(0, x))), 6) for x in eu])
    say("  sv(M_dn) =", [round(float(np.sqrt(max(0, x))), 6) for x in ed])
    say("  H_u = M_u M_u^dag:\n" + str(np.round(Hu, 6)))
    say("  Canonical |V| = |U_u^dag * I_3| (rows=0, heavy1, heavy2):\n" + str(np.round(np.abs(V_canon), 6)))
    say("  Zero mode row |V[0, :]|^2:", np.round(np.abs(V_canon[0, :])**2, 6).tolist())
    # Note the U(2) degeneracy between row 1 and row 2!
    RES["cases"][cname] = dict(sv_u=[round(float(np.sqrt(max(0, x))), 6) for x in eu],
                               zero_row_sq=np.round(np.abs(V_canon[0, :])**2, 6).tolist(),
                               canon_angles=pdg_angles(V_canon))

# Check what happens when down degeneracy is lifted!
# Test two natural down degeneracy liftings:
# (L1) Second-order cross-links {(0,3),(0,4),(1,3),...} / all 20 Higgs with small eps (like B5 Case 6)
# (L2) Small unequal contributions on L_0^{tri} = {L^0_{01}, L^0_{02}, L^0_{12}} added to h34_L0!
say("\n=== What lifts M_down = v_{34} I_3 and M_up twofold massive degeneracy? ===")
h_cross_L0 = [i for i in HIGGS_A if Qch[i] == 0 and KIND[i] == 'L' and len(set(SET[i]) & {0,1,2}) == 1]
h_cross_Lbar0 = [i for i in HIGGS_A if Qch[i] == 0 and KIND[i] == 'Lbar' and len(set(SET[i]) & {0,1,2}) == 1]
say("Cross neutral Higgs count:", len(h_cross_L0), "L^0,", len(h_cross_Lbar0), "Lbar^0")
# Does h_tri L^0 couple Q_d to d^c inside TRIPLE45?!
Md_triL0 = build_M(qd0, dc0, {h: 1.0 for h in htri_L0})
say("M_down from htri_L0 alone (inside TRIPLE45):\n" + str(np.real(Md_triL0)))
# Wait! Does htri_L0 couple Q_u to u^c? Check:
Mu_triL0 = build_M(qu0, uc0, {h: 1.0 for h in htri_L0})
say("M_up from htri_L0 alone:\n" + str(np.real(Mu_triL0)))
# Does h34_Lbar0 couple Q_u to u^c?
Mu_34Lbar0 = build_M(qu0, uc0, {h34_Lbar0: 1.0})
say("M_up from h34_Lbar0 alone:\n" + str(np.real(Mu_34Lbar0)))

# Wait: also check 10x5 / 10x10 Q vs u^c / d^c across ALL 5 places (not just TRIPLE45) or Schur complement from B5 Case 6!
# If cross Higgs eps_c (with 8 safe singlets v_S = 1) lift M_down via Schur complement on 55:
# Build full 200x200 or just check what entries M_down gets at O(eps_c^2 / v_S) in B5!
# Let's include direct check on TRIPLE45 + cross neutral Higgs + safe singlets for lifting both degeneracies!
ALL_R = R
NEG = np.array([IDX[tuple(-int(v) for v in r)] for r in R])
FIFTYFIVE = [i for i in MAT_A if SET[i] and not set(SET[i]) <= {0, 1, 2}]
ALL200 = MAT_A + [int(NEG[i]) for i in MAT_A]
safe_singlets = [i for i in range(N) if LA[i]['col']=='1' and LA[i]['wk']=='1' and LA[i]['Y']==0
                 and not any(rid(-(R[i]+R[x])) is not None for x in TRIPLE45)]

def schur_mixing(v_tri_dict, v_34, v_cross_dict, v_safe_dict):
    vevs = {}
    vevs.update(v_tri_dict)
    vevs[h34_L0] = v_34
    vevs.update(v_cross_dict)
    vevs.update(v_safe_dict)
    M = np.zeros((200, 200), dtype=complex)
    pos = {r: k for k, r in enumerate(ALL200)}
    for ia, a in enumerate(ALL200):
        for ib, b in enumerate(ALL200):
            h = rid(-(R[a]+R[b]))
            if h is not None and h in vevs:
                M[ia, ib] += vevs[h] * T_trilin(a, b, h)
    idx_L = [pos[r] for r in TRIPLE45] + [pos[int(NEG[r])] for r in TRIPLE45]
    idx_H = [pos[r] for r in FIFTYFIVE] + [pos[int(NEG[r])] for r in FIFTYFIVE]
    ML = M[np.ix_(idx_L, idx_L)]
    MH = M[np.ix_(idx_H, idx_H)]
    MLH = M[np.ix_(idx_L, idx_H)]
    MHL = M[np.ix_(idx_H, idx_L)]
    Meff = (ML - MLH @ np.linalg.pinv(MH, rcond=1e-10) @ MHL)[:45, :45]
    tpos = {r: k for k, r in enumerate(TRIPLE45)}
    Mu = Meff[np.ix_([tpos[r] for r in qu0], [tpos[r] for r in uc0])]
    Md = Meff[np.ix_([tpos[r] for r in qd0], [tpos[r] for r in dc0])]
    eu, Uu = np.linalg.eigh(Mu @ Mu.conj().T)
    ed, Ud = np.linalg.eigh(Md @ Md.conj().T)
    V = Uu.conj().T @ Ud
    return eu, ed, V, Mu, Md

rng = np.random.default_rng(7)
v_safe = {s: 1.0 + 0.1*k for k, s in enumerate(safe_singlets)}
v_cross_uniform = {h: 0.05 for h in h_cross_L0 + h_cross_Lbar0}
v_cross_rand = {h: 0.05 * float(rng.uniform(0.5, 1.5)) * np.exp(1j*float(rng.uniform(0, 2*np.pi)))
                for h in h_cross_L0 + h_cross_Lbar0}

for tag, vtri, vcross in [
    ("equal_tri + uniform_cross(0.05)", {h: 0.2 for h in htri_Lbar0}, v_cross_uniform),
    ("unequal_tri + uniform_cross(0.05)", {htri_Lbar0[0]: 0.20, htri_Lbar0[1]: 0.21, htri_Lbar0[2]: 0.19}, v_cross_uniform),
    ("unequal_tri + generic_complex_cross(0.05)", {htri_Lbar0[0]: 0.20, htri_Lbar0[1]: 0.21*np.exp(0.3j), htri_Lbar0[2]: 0.19}, v_cross_rand),
]:
    eu, ed, V, Mu, Md = schur_mixing(vtri, 0.1, vcross, v_safe)
    ang = pdg_angles(V)
    say(f"\n  Schur [{tag}]:")
    say("    sv_u =", [round(float(np.sqrt(max(0, x))), 7) for x in eu])
    say("    sv_d =", [round(float(np.sqrt(max(0, x))), 7) for x in ed])
    say("    |V|  =\n" + str(np.round(np.abs(V), 6)))
    say("    angles =", {k: v for k, v in ang.items() if k != 'absV'})
    RES[tag] = dict(sv_u=[round(float(np.sqrt(max(0, x))), 7) for x in eu],
                    sv_d=[round(float(np.sqrt(max(0, x))), 7) for x in ed],
                    angles=ang)

json.dump(RES, open(D / "results.json", "w"), indent=1, default=str)
(D / "out.txt").write_text("\n".join(OUT) + "\n")
say(f"\nDone in {time.time()-T0:.1f}s")
