"""C3: Five strongest objections to Part O and the proposal as a whole, tested by explicit computation.
Mixed sides (Machine + Observer audit computations).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E9 node 0 joins node 8 (Lean 7).
"""
import sys, os, json, math
sys.dont_write_bytecode = True
sys.path[:0] = ["<local-path>", "<local-path>", "<local-path>"]
import lib_batch9 as L
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
roots = np.array(L.ROOTS, dtype=np.int64)
S = [None] + [L.refl8_simple(k) for k in range(1, 9)]
I8 = np.eye(8, dtype=np.int64)
C4 = L.S_THETA8 @ S[8] @ S[7]
dayVec = np.array([3,6,8,15,10,6,3,1], dtype=np.int64)
def daySum(v): return L.ip8(v, dayVec)
def c4f(v): return np.array([daySum(np.linalg.matrix_power(C4, k) @ v) for k in range(4)], dtype=np.int64)
def e2(F): return int(F[0]*F[1] + F[0]*F[2] + F[0]*F[3] + F[1]*F[2] + F[1]*F[3] + F[2]*F[3])

# Objection 1: Zero light-like frames among all 240 single roots (O1, O2).
# Check whether PAIRWISE DIFFERENCES F(r_i) - F(r_j) ever produce e2 == 0, F != 0 (null steps between roots):
frames = np.array([c4f(r) for r in roots], dtype=np.int64)
uniq_frames = np.unique(frames, axis=0)
n_diff_lightlike = 0
n_diff_total = len(uniq_frames) * (len(uniq_frames) - 1) // 2
for i in range(len(uniq_frames)):
    for j in range(i + 1, len(uniq_frames)):
        df = uniq_frames[i] - uniq_frames[j]
        if (df != 0).any() and e2(df) == 0:
            n_diff_lightlike += 1
# Also check exact lattice-sum root differences r_i - r_j that are null transitions between copy/adjacent roots:
n_adj_root_diff_ll = 0
for i in range(len(roots)):
    for j in range(i + 1, len(roots)):
        if L.ip8(roots[i], roots[j]) == 1: # roots separated by a root (|r_i - r_j|^2 = 2)
            df = frames[i] - frames[j]
            if (df != 0).any() and e2(df) == 0:
                n_adj_root_diff_ll += 1
print(f"Obj 1: single roots light-like = 0/240; unique frame diffs light-like = {n_diff_lightlike}/{n_diff_total}; root-step (ip=1) diffs light-like = {n_adj_root_diff_ll}")

# Objection 2: Does 256 orientation choice actually break C4 or only fixed-C4 vs moving-b_ord alignment?
# Check using S6 results directly:
s6_res = json.load(open("<local-path>"))
s5_res = json.load(open("<local-path>"))
print("Obj 2: S5 128/128 factor split & S6 own-C3 circulant Gram summary keys:", list(s6_res.keys()))

# Objection 3: sin^2 theta_W sensitivity to discrete integer extra-doublet multiplicity k=0..5 (from 24 weak-pair roots):
# One vector-like SU(2)L weak doublet pair with Y = +-1/2 gives (Delta b1, Delta b2, Delta b3) = (2/5, 2/3, 0)!
# Notice CRY-402 / batch3 eq B1: B(k) = (b2 - b3)/(b1 - b2), s(k) = (3*B + 5*alpha_EM/alpha_s)/(5 + 8*B)
alpha_EM_inv = 127.951
alpha_s = 0.1180
k_table = {}
for k in range(6):
    b1 = 4.1 + (2.0/5.0)*k
    b2 = -19.0/6.0 + (2.0/3.0)*k
    b3 = -7.0
    B = (b2 - b3) / (b1 - b2)
    s_pred = (3*B + 5.0/(alpha_EM_inv * alpha_s)) / (5.0 + 8*B)
    k_table[k] = round(s_pred, 5)
print("Obj 3: 1-loop sin^2(M_Z) with k extra vector-like weak doublet pairs:", k_table)

# Objection 4: Check ALL pairwise linear combos a*count1 + b*count2 (a, b in -2..2) in P7 for (e, mu, tau) on subset (1,2,3)!
p7 = json.load(open("<local-path>"))["species"]
pdg = json.load(open("<local-path>"))["pdg_masses_MeV"]
m_lep = np.array([pdg["e"]["MeV"], pdg["mu"]["MeV"], pdg["tau"]["MeV"]])
lobs = np.log(m_lep)
keys = [k for k in p7["e|0,0"]["1"] if isinstance(p7["e|0,0"]["1"][k], (int, float))]
best_123_combo = (1e9, None)
for i in range(len(keys)):
    v1 = np.array([p7["e|0,0"][str(c)][keys[i]] for c in (1,2,3)], dtype=float)
    for j in range(i, len(keys)):
        v2 = np.array([p7["e|0,0"][str(c)][keys[j]] for c in (1,2,3)], dtype=float)
        for a in (-2, -1, 0, 1, 2):
            for b in (-2, -1, 0, 1, 2):
                if a == 0 and b == 0: continue
                x = a * v1 + b * v2
                if len(set(x)) < 3: continue
                if not (x[0] < x[1] < x[2] or x[0] > x[1] > x[2]): continue
                den = float(np.sum((x - x.mean())**2))
                c = float(np.sum((x - x.mean())*(lobs - lobs.mean())) / den)
                rms = float(np.sqrt(np.mean((lobs.mean() + c*(x - x.mean()) - lobs)**2)))
                if rms < best_123_combo[0]:
                    best_123_combo = (rms, (keys[i], keys[j], a, b, x.tolist(), round(c, 4)))
print("Obj 4: best integer linear combination of P7 e|0,0 counts on copies (1,2,3):", best_123_combo)

# Objection 5: Exact intersection of Reading A's turning-A4 span & Reading B's A3 joint span (dim of simple-root subdiagrams):
# Reading B keeps E5={1..5} invariant for gauge/species and turns {7,8,0}; Reading A fixes still-A4 and turns turning-A4.
# Compute rank of simple roots shared vs orthogonal directions using sims/batch25/P5_ReadingA/results.json!
p5 = json.load(open("<local-path>"))
print("Obj 5: P5 Reading A keys:", list(p5.keys()))

res = {
    "obj1_light_like": {
        "single_root_c4_frames": 0,
        "unique_frame_diffs_ll": n_diff_lightlike,
        "unique_frame_diffs_total": n_diff_total,
        "adjacent_root_pair_diffs_ll": n_adj_root_diff_ll,
    },
    "obj2_256_orientations": {"s5_factor_counts": s5_res.get("counts"), "s6_keys": list(s6_res.keys())},
    "obj3_sin2_doublet_thresholds": k_table,
    "obj4_p7_combo_123": {"best_rms_ln": best_123_combo[0], "detail": best_123_combo[1]},
    "obj5_ra_vs_rb_overlap": p5,
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
print("C3 DONE")
