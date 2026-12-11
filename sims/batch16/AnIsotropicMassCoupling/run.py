#!/usr/bin/env python3
"""B9 AnIsotropicMassCoupling:
1. Exact wire symmetry & commutant of O_h (and O, A_4, S_3) on the 16 wires of the BCC walk
   (matching Batch 15 TheOrderOfTheThirds & FifteenConjugationsOnTheWalk: UL = V_L, UR = S8 V_R S8).
2. Commutant algebra of U0_exp(q) (and canonical O_h intertwiners).
3. Test all unitary mass couplings M in the commutant vs X16 = swapW(T1):
   (i) mass shell across all 23 W-rings;
   (ii) O(|q|^2) isotropy across all 13 cube directions (1-tick & 30-tick day);
   (iii) parity q -> -q and order reversal (0,1,2) <-> (2,1,0);
   (iv) fixed hop order vs cyclic-3 vs Strang-symmetrized vs exp(generator) step;
   (v) electron-mass anisotropy scale at physical m_e (from sims/run1877/pdg_raw.json).
"""
import sys, json, itertools, math, time
sys.dont_write_bytecode = True
ROOT = "<local-path>"
for p in ("sims/batch9", "sims/run1660", "sims/run1803"):
    sys.path.insert(0, ROOT + "/" + p)
import numpy as np
from scipy.linalg import null_space, expm
from pathlib import Path
import lib_batch9 as ln9
import lib1659 as LB
import lib03

D = Path(__file__).resolve().parent
OUT = []
RES = {}
T0 = time.time()

def say(*args):
    s = " ".join(str(a) for a in args)
    print(s, flush=True)
    OUT.append(s)

I4 = np.eye(4, dtype=complex)
I8 = np.eye(8, dtype=complex)
I16 = np.eye(16, dtype=complex)
Z8 = np.zeros((8, 8), dtype=complex)
S8 = LB.S8.real.astype(float).astype(complex)
Rev = LB.Rev.real.astype(float).astype(complex)
T1 = LB.T1.real.astype(float).astype(complex)
X16 = lib03.X16.real.astype(float).astype(complex)
Lq = [x.astype(complex) for x in LB.L]
Rq = [x.astype(complex) for x in LB.R]
Zc = np.diag(np.r_[np.ones(8), -np.ones(8)]).astype(complex)

def Fh(a, angle, G):
    return math.cos(angle / 2.0) * I4 - math.sin(angle / 2.0) * G[a]

def V_ord(qv, G, order=(0, 1, 2)):
    A = Fh(order[2], qv[order[2]], G) @ Fh(order[1], qv[order[1]], G) @ Fh(order[0], qv[order[0]], G)
    B = Fh(order[0], qv[order[0]], G) @ Fh(order[1], qv[order[1]], G) @ Fh(order[2], qv[order[2]], G)
    return Rev @ LB.blk(A, B) @ S8

def V_strang1(qv, G):
    A = Fh(0, qv[0]/2, G) @ Fh(1, qv[1]/2, G) @ Fh(2, qv[2], G) @ Fh(1, qv[1]/2, G) @ Fh(0, qv[0]/2, G)
    B = Fh(2, qv[2]/2, G) @ Fh(1, qv[1]/2, G) @ Fh(0, qv[0], G) @ Fh(1, qv[1]/2, G) @ Fh(2, qv[2]/2, G)
    return Rev @ LB.blk(A, B) @ S8

def V_exp(qv, G):
    H = -0.5 * sum(qv[a] * G[a] for a in range(3))
    A = expm(H)
    return Rev @ LB.blk(A, A) @ S8

def U0_ord(qv, order=(0, 1, 2)):
    UL = V_ord(qv, Lq, order)
    UR = S8 @ V_ord(qv, Rq, order) @ S8
    return np.block([[UL, Z8], [Z8, UR]])

def U0_strang(qv):
    UL = V_strang1(qv, Lq)
    UR = S8 @ V_strang1(qv, Rq) @ S8
    return np.block([[UL, Z8], [Z8, UR]])

def U0_exp(qv):
    UL = V_exp(qv, Lq)
    UR = S8 @ V_exp(qv, Rq) @ S8
    return np.block([[UL, Z8], [Z8, UR]])

U0_0 = U0_ord([0.0, 0.0, 0.0])

# --- 1. Exact O_h action & Commutant Algebra on C^16 ---
Oh = []
for p in itertools.permutations(range(3)):
    for signs in itertools.product([-1, 1], repeat=3):
        M3 = np.zeros((3, 3), dtype=int)
        for i in range(3):
            M3[i, p[i]] = signs[i]
        det = int(round(np.linalg.det(M3)))
        Oh.append((p, signs, M3, det))

rng = np.random.default_rng(12345)
qs_rand = rng.uniform(-0.7, 0.7, size=(6, 3))

def find_intertwiners(M3, ops_fn, dim=16):
    I = np.eye(dim, dtype=complex)
    rows = []
    for qv in qs_rand:
        A = ops_fn(qv)
        B = ops_fn(M3 @ qv)
        rows.append(np.kron(I, A.T) - np.kron(B, I))
    ns = null_space(np.vstack(rows), rcond=1e-9)
    return [ns[:, c].reshape(dim, dim) for c in range(ns.shape[1])]

say("=== 1. Commutant of U0(q) and Canonical O_h Action on 16 Wires ===")
comm_I_16 = find_intertwiners(np.eye(3), U0_exp, 16)
comm_I_L  = find_intertwiners(np.eye(3), lambda q: V_exp(q, Lq), 8)
comm_I_R  = find_intertwiners(np.eye(3), lambda q: S8 @ V_exp(q, Rq) @ S8, 8)
say(f"Commutant of U0_exp(q) for all q on C^16: dim = {len(comm_I_16)} (L8: {len(comm_I_L)}, R8: {len(comm_I_R)})")

comm_ord_16 = find_intertwiners(np.eye(3), lambda q: U0_ord(q, (0, 1, 2)), 16)
say(f"Commutant of U0_ord(q, (0,1,2)) for all q on C^16: dim = {len(comm_ord_16)}")

def find_Oh_with_X16(M3, ops_fn):
    rows = [np.kron(I16, X16.T) - np.kron(X16, I16)]
    for qv in qs_rand:
        A = ops_fn(qv)
        B = ops_fn(M3 @ qv)
        rows.append(np.kron(I16, A.T) - np.kron(B, I16))
    ns = null_space(np.vstack(rows), rcond=1e-9)
    return [ns[:, c].reshape(16, 16) for c in range(ns.shape[1])]

dim_L8_hist = {}; dim_16_hist = {}; dim_16_X16_hist = {}
unitary_Oh_X16 = []
for idx, (p, signs, M3, det) in enumerate(Oh):
    b8 = find_intertwiners(M3, lambda q: V_exp(q, Lq), 8)
    b16 = find_intertwiners(M3, U0_exp, 16)
    b16x = find_Oh_with_X16(M3, U0_exp)
    dim_L8_hist[len(b8)] = dim_L8_hist.get(len(b8), 0) + 1
    dim_16_hist[len(b16)] = dim_16_hist.get(len(b16), 0) + 1
    dim_16_X16_hist[len(b16x)] = dim_16_X16_hist.get(len(b16x), 0) + 1
    if len(b16x) > 0:
        for _ in range(5):
            c = rng.normal(size=len(b16x)) + 1j * rng.normal(size=len(b16x))
            Mmat = sum(ci * bi for ci, bi in zip(c, b16x))
            if np.linalg.matrix_rank(Mmat, tol=1e-7) == 16:
                Up, _, Vhp = np.linalg.svd(Mmat)
                Uc = Up @ Vhp
                err = max(np.max(np.abs(Uc @ U0_exp(qv) - U0_exp(M3 @ qv) @ Uc)) for qv in qs_rand[:2])
                if err < 1e-8:
                    unitary_Oh_X16.append((idx, p, signs, det, Uc))
                    break

say(f"V_exp(q, Lq) 8-wire O_h intertwiner dims: {dim_L8_hist}")
say(f"U0_exp(q) 16-wire O_h intertwiner dims: {dim_16_hist}")
say(f"U0_exp(q) + [R, X16]=0 O_h intertwiner dims: {dim_16_X16_hist} (unitary reps found: {len(unitary_Oh_X16)}/48)")

say(f"X16 U0_exp(q) X16 - U0_exp(-q) err: {max(np.max(np.abs(X16 @ U0_exp(qv) @ X16 - U0_exp(-qv))) for qv in qs_rand):.2e}")
say(f"X16 U0_ord(q,(0,1,2)) X16 - U0_ord(-q,(0,1,2)) err: {max(np.max(np.abs(X16 @ U0_ord(qv,(0,1,2)) @ X16 - U0_ord(-qv,(0,1,2)))) for qv in qs_rand):.2e}")

rows_ohx = [np.kron(I16, Rg.T) - np.kron(Rg, I16) for _, _, _, _, Rg in unitary_Oh_X16]
ns_ohx = null_space(np.vstack(rows_ohx), rcond=1e-9) if rows_ohx else np.zeros((256, 0))
comm_OhX = [ns_ohx[:, c].reshape(16, 16) for c in range(ns_ohx.shape[1])]
say(f"Joint commutant of O_h-with-X16 rep (size {len(unitary_Oh_X16)}): dim = {len(comm_OhX)}")

def in_span(mat, basis):
    if not basis: return 1.0
    B = np.column_stack([b.flatten() for b in basis])
    coeffs, _, _, _ = np.linalg.lstsq(B, mat.flatten(), rcond=None)
    return float(np.linalg.norm(B @ coeffs - mat.flatten()))

say(f"In comm_I_16 (commutes with all U0_exp(q)): dist(I16)={in_span(I16, comm_I_16):.2e}, dist(Zc)={in_span(Zc, comm_I_16):.2e}, dist(U0_0)={in_span(U0_0, comm_I_16):.2e}, dist(X16)={in_span(X16, comm_I_16):.2e}")
say(f"In comm_OhX (commutes with X16 & O_h):    dist(I16)={in_span(I16, comm_OhX):.2e}, dist(Zc)={in_span(Zc, comm_OhX):.2e}, dist(U0_0)={in_span(U0_0, comm_OhX):.2e}, dist(X16)={in_span(X16, comm_OhX):.2e}")

def herm_ortho(basis):
    out = []
    for B in basis:
        for H in ((B + B.conj().T)/2, (B - B.conj().T)/(2j)):
            if np.linalg.norm(H) > 1e-8:
                v = H.copy()
                for u in out:
                    v = v - np.real(np.trace(u.conj().T @ v)) * u
                nrm = np.linalg.norm(v)
                if nrm > 1e-7: out.append(v / nrm)
    return out

herm_I16 = herm_ortho(comm_I_16)
herm_OhX = herm_ortho(comm_OhX)
say(f"Hermitian basis dims: comm_I_16 -> {len(herm_I16)}, comm_OhX -> {len(herm_OhX)}")

for lbl, hlist in [("U0_exp(q) irreps", herm_I16), ("O_h+X16 irreps", herm_OhX)]:
    if not hlist: continue
    Hr = sum(float(rng.normal()) * H for H in hlist)
    ev, _ = np.linalg.eigh(Hr)
    cls = []
    for e in ev:
        if not cls or abs(e - cls[-1][0]) > 1e-5: cls.append([e, 1])
        else: cls[-1][1] += 1
    say(f"  {lbl}: cluster multiplicities = {[c[1] for c in cls]} (total {sum(c[1] for c in cls)})")

RES["commutant"] = {
    "dim_comm_U0_exp": len(comm_I_16),
    "dim_comm_U0_ord": len(comm_ord_16),
    "dim_L8_Oh_hist": {str(k): v for k, v in dim_L8_hist.items()},
    "dim_16_Oh_hist": {str(k): v for k, v in dim_16_hist.items()},
    "dim_16_OhX_hist": {str(k): v for k, v in dim_16_X16_hist.items()},
    "unitary_OhX_count": len(unitary_Oh_X16),
    "dim_comm_OhX": len(comm_OhX),
    "X16_in_comm_OhX": in_span(X16, comm_OhX) < 1e-9,
    "U0_0_in_comm_OhX": in_span(U0_0, comm_OhX) < 1e-9,
    "Zc_in_comm_I16": in_span(Zc, comm_I_16) < 1e-9,
}

# --- 2. 23 W-rings & 13 Cube Probe Directions ---
R = np.array(ln9.ROOTS, dtype=np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
W = ln9.W_MAT.astype(np.int64)
Widx = [IDX[tuple(int(x) for x in (W @ r))] for r in R]
C8o = ln9.word12(ln9.OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
Tm0 = np.rint(ln9.BASIS_INV12.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ ln9.BASIS_MAT12.T).astype(np.int64)
gv = Tm0[8, :8].copy()
GAIN = np.array([int(gv @ r) for r in R])

seen = set(); rings = []
for i in range(240):
    if i in seen: continue
    o = [i]
    while Widx[o[-1]] != i: o.append(Widx[o[-1]])
    seen |= set(o); rings.append(o)
rg30 = [[int(GAIN[o[t % len(o)]]) for t in range(30)] for o in rings]

PROBE_DIRS = []
for i in range(3):
    v = [0,0,0]; v[i] = 1; PROBE_DIRS.append(v)
for i, j in itertools.combinations(range(3), 2):
    for s in (1, -1):
        v = [0,0,0]; v[i] = 1; v[j] = s; PROBE_DIRS.append(v)
for sx, sy, sz in [(1,1,1), (1,1,-1), (1,-1,1), (-1,1,1)]:
    PROBE_DIRS.append([sx, sy, sz])

def M_x16(m):
    return math.cos(m)*I16 - 1j*math.sin(m)*X16

def make_1tick(Mmat, kind):
    def fn(qv, gains, m):
        if kind == "ord012": U = U0_ord(qv, (0, 1, 2))
        elif kind == "ord210": U = U0_ord(qv, (2, 1, 0))
        elif kind == "strang": U = U0_strang(qv)
        elif kind == "exp": U = U0_exp(qv)
        return Mmat @ U
    return fn

def make_day(Mmat, kind, sched=((0,1,2),)):
    def fn(qv, gains, m):
        Wday = I16.copy()
        for t, g in enumerate(gains):
            gq = g * np.asarray(qv, float)
            if kind == "ord":
                U = U0_ord(gq, sched[t % len(sched)])
            elif kind == "strang":
                U = U0_strang(gq)
            elif kind == "exp":
                U = U0_exp(gq)
            Wday = (Mmat @ U) @ Wday
        return Wday
    return fn

def analyze_curv(label, step_fn, gains, m=0.05, qmag=1e-3):
    W0 = step_fn(np.zeros(3), gains, m)
    ang0 = np.sort(np.angle(np.linalg.eigvals(W0)))
    all_c = {}
    specs = {}
    for v in PROBE_DIRS:
        u = np.asarray(v, float); u = u / np.linalg.norm(u)
        Wq = step_fn(qmag * u, gains, m)
        angq = np.sort(np.angle(np.linalg.eigvals(Wq)))
        specs[tuple(v)] = angq
        diff = ((angq - ang0 + math.pi) % (2 * math.pi)) - math.pi
        all_c[tuple(v)] = np.sort(diff / (qmag ** 2))
    vals = list(all_c.values())
    dir_spread = float(max(np.max(np.abs(a - b)) for a in vals for b in vals))
    ang2 = np.sort(np.angle(np.linalg.eigvals(step_fn(2*qmag*np.array([1.0,0,0]), gains, m))))
    d1 = ((specs[(1,0,0)] - ang0 + math.pi) % (2*math.pi)) - math.pi
    d2 = ((ang2 - ang0 + math.pi) % (2*math.pi)) - math.pi
    lin_slope = float(np.max(np.abs(d2/4.0 - d1))) / qmag
    par_diff = 0.0
    for v in PROBE_DIRS:
        u = -np.asarray(v, float); u = u / np.linalg.norm(u)
        angm = np.sort(np.angle(np.linalg.eigvals(step_fn(qmag * u, gains, m))))
        par_diff = max(par_diff, float(np.max(np.abs(angm - specs[tuple(v)]))) / (qmag ** 2))
    pos_c_x = [round(float(all_c[(1,0,0)][i]), 5) for i in range(len(ang0)) if ang0[i] > 0.01]
    pos_c_d = [round(float(all_c[(1,1,1)][i]), 5) for i in range(len(ang0)) if ang0[i] > 0.01]
    abs_gaps = sorted(set(round(abs(float(x)), 5) for x in ang0))
    return dict(label=label, abs_gaps=abs_gaps, lin_slope=lin_slope, dir_spread=dir_spread,
                parity_diff=par_diff, pos_c_x=pos_c_x[:4], pos_c_d=pos_c_d[:4],
                max_abs_c2=float(max(np.max(np.abs(c)) for c in vals)))

g_ring2 = rg30[2]
say(f"\n=== 2. Ring 2 (L={len(rings[2])}, gains[:10]={g_ring2[:10]}) & Single-Tick Tests (m=0.05) ===")

cands = [("X16 (run1660)", X16), ("Zc (chiral diag)", Zc), ("U0_0 (diag)", U0_0)]
for i, H in enumerate(herm_OhX):
    ev = np.linalg.eigvalsh(H)
    cands.append((f"OhX_H{i}", H / max(abs(ev.max()), abs(ev.min()))))

RES["single_tick"] = []
say("Single tick (g=1, m=0.05):")
for name, H in cands:
    Mm = expm(-1j * 0.05 * H)
    for kind in ("ord012", "strang", "exp"):
        r = analyze_curv(f"{name} | {kind}", make_1tick(Mm, kind), g_ring2, m=0.05)
        RES["single_tick"].append(r)
        if name in ("X16 (run1660)", "OhX_H0", "OhX_H1", "OhX_H2") or r["dir_spread"] < 1e-6:
            say(f"  {r['label']:26s}: gaps={r['abs_gaps']} lin={r['lin_slope']:.2e} spread={r['dir_spread']:.4e} x={r['pos_c_x'][:3]} d={r['pos_c_d'][:3]}")

RES["ring2_day"] = []
say("\n30-tick Ring 2 (m=0.05):")
for name, H in cands:
    Mm = expm(-1j * 0.05 * H)
    for kind, sched, sname in [
        ("ord", ((0,1,2),), "ord012"),
        ("ord", ((0,1,2),(1,2,0),(2,0,1)), "ord_cyc3"),
        ("ord", ((0,1,2),(1,2,0),(2,0,1),(2,1,0),(0,2,1),(1,0,2)), "ord_all6"),
        ("strang", None, "strang"),
        ("exp", None, "exp"),
    ]:
        r = analyze_curv(f"{name} | {sname}", make_day(Mm, kind, sched if sched else ((0,1,2),)), g_ring2, m=0.05)
        RES["ring2_day"].append(r)
        if name in ("X16 (run1660)", "OhX_H0", "OhX_H1", "OhX_H2") or sname in ("ord012", "exp"):
            say(f"  {r['label']:26s}: gaps={r['abs_gaps']} lin={r['lin_slope']:.2e} spread={r['dir_spread']:.4e} par={r['parity_diff']:.2e} x={r['pos_c_x'][:3]} d={r['pos_c_d'][:3]}")

say("\n=== 3. All 23 W-rings (m=0.05) with X16: Mass Shell & Isotropy ===")
Mm_x16 = M_x16(0.05)
ring_table = []
for ri, ring in enumerate(rings):
    g30 = rg30[ri]
    ro = analyze_curv(f"r{ri}_ord", make_day(Mm_x16, "ord", ((0,1,2),)), g30)
    rc = analyze_curv(f"r{ri}_cyc", make_day(Mm_x16, "ord", ((0,1,2),(1,2,0),(2,0,1))), g30)
    rs = analyze_curv(f"r{ri}_str", make_day(Mm_x16, "strang"), g30)
    re = analyze_curv(f"r{ri}_exp", make_day(Mm_x16, "exp"), g30)
    row = dict(ring=ri, L=len(ring), sum30=sum(g30), gaps=ro["abs_gaps"],
               ord_lin=ro["lin_slope"], ord_spread=ro["dir_spread"], cyc3_spread=rc["dir_spread"],
               str_spread=rs["dir_spread"], exp_spread=re["dir_spread"],
               exp_x=re["pos_c_x"], exp_d=re["pos_c_d"])
    ring_table.append(row)
    if ri in (0, 2, 8, 12, 20, 22):
        say(f"  ring {ri:2d} (L={len(ring):2d}, sum30={sum(g30):2d}): gaps={ro['abs_gaps']} | spread ord={ro['dir_spread']:.5f}, cyc3={rc['dir_spread']:.5f}, str={rs['dir_spread']:.2e}, exp={re['dir_spread']:.2e} | exp_x={re['pos_c_x'][:2]}")
RES["all_23_rings"] = ring_table
say("Across all 23 rings (max over 23 rings):")
say("  max ord012 spread :", max(r["ord_spread"] for r in ring_table))
say("  max cyc3   spread :", max(r["cyc3_spread"] for r in ring_table))
say("  max strang spread :", max(r["str_spread"] for r in ring_table))
say("  max exp    spread :", max(r["exp_spread"] for r in ring_table))

say("\n=== 4. Commutant Algebra Scan (comm_OhX) on Ring 2 Day ===")
best_OhX_ord = 1e9; best_OhX_exp = 1e9
for _ in range(30):
    if not herm_OhX: break
    H = sum(float(rng.normal()) * h for h in herm_OhX)
    ev = np.linalg.eigvalsh(H)
    H = H / max(abs(ev.max()), abs(ev.min()))
    Mm = expm(-1j * 0.05 * H)
    W0 = make_day(Mm, "ord", ((0,1,2),))(np.zeros(3), g_ring2, 0.05)
    if np.std(np.angle(np.linalg.eigvals(W0))) < 1e-4: continue
    ro = analyze_curv("t", make_day(Mm, "ord", ((0,1,2),)), g_ring2)
    re = analyze_curv("t", make_day(Mm, "exp"), g_ring2)
    best_OhX_ord = min(best_OhX_ord, ro["dir_spread"])
    best_OhX_exp = min(best_OhX_exp, re["dir_spread"])
say(f"Non-scalar H in comm_OhX (dim {len(herm_OhX)}): min ord012 spread={best_OhX_ord:.3e}, min exp spread={best_OhX_exp:.3e}")

say("\n=== 5. Parity (q->-q) and Order Reversal (0,1,2)<->(2,1,0) on Ring 2 (X16) ===")
for kind, sname in [("ord", "ord012"), ("strang", "strang"), ("exp", "exp")]:
    fn_f = make_day(Mm_x16, kind, ((0,1,2),))
    fn_r = make_day(Mm_x16, kind, ((2,1,0),))
    max_rev = 0.0
    for v in PROBE_DIRS:
        u = np.asarray(v, float) / np.linalg.norm(v) * 1e-3
        sf = np.sort(np.angle(np.linalg.eigvals(fn_f(u, g_ring2, 0.05))))
        sr = np.sort(np.angle(np.linalg.eigvals(fn_r(u, g_ring2, 0.05))))
        max_rev = max(max_rev, float(np.max(np.abs(sf - sr))) / 1e-6)
    par_diff = analyze_curv(sname, fn_f, g_ring2)["parity_diff"]
    say(f"  {sname:8s}: parity_diff={par_diff:.3e}, reversal_diff={max_rev:.3e}")

# --- 6. Electron-Mass Anisotropy Scale from PDG ---
say("\n=== 6. Physical Electron-Mass Anisotropy Scale (sims/run1877/pdg_raw.json) ===")
pdg_raw = json.load(open(ROOT + "/sims/run1877/pdg_raw.json"))
s003m = json.loads(pdg_raw["S003M"])
m_e_MeV = float(s003m["pdg_values"][0]["value"])
m_e_GeV = m_e_MeV * 1e-3
M_Pl_GeV = 1.22089e19
nu_e_Pl = m_e_GeV / M_Pl_GeV
say(f"PDG S003M m_e = {m_e_MeV:.11f} MeV ({m_e_GeV:.8e} GeV), nu_e (Planck) = {nu_e_Pl:.4e}")

RES["electron_scale"] = {"m_e_MeV": m_e_MeV, "m_e_GeV": m_e_GeV, "nu_e_Planck": nu_e_Pl, "m_scan": []}
for m in (1e-4, 5e-4, 1e-3, 1e-2, 5e-2):
    Mm = M_x16(m)
    gap0 = 30.0 * m
    qmag = 1e-4
    ux = np.array([1.0, 0, 0]); ud = np.array([1.0, 1.0, 1.0]) / math.sqrt(3)
    row = {"m": m, "gap0": gap0}
    for tag, kind in [("ord012", "ord"), ("strang", "strang"), ("exp", "exp")]:
        fn = make_day(Mm, kind, ((0,1,2),))
        wx = np.sort([a for a in np.angle(np.linalg.eigvals(fn(qmag*ux, g_ring2, m))) if a > 0])
        wd = np.sort([a for a in np.angle(np.linalg.eigvals(fn(qmag*ud, g_ring2, m))) if a > 0])
        cx = (wx**2 - gap0**2) / (qmag**2)
        cd = (wd**2 - gap0**2) / (qmag**2)
        dir_sp = float(np.max(np.abs(cx - cd)))
        within_sp = float(np.max(cx) - np.min(cx))
        mean_c = float(np.mean(np.concatenate([cx, cd])))
        frac = dir_sp / mean_c if abs(mean_c) > 1e-12 else 0.0
        row[tag] = dict(mean_dw2dq2=mean_c, dir_spread=dir_sp, within_split=within_sp, frac_aniso=frac)
    say(f"  m={m:6.4f}: ord012 dw2/dq2={row['ord012']['mean_dw2dq2']:.3f} dir_sp={row['ord012']['dir_spread']:.4f} frac_dir={row['ord012']['frac_aniso']:.4f} | strang dir_sp={row['strang']['dir_spread']:.2e} | exp dir_sp={row['exp']['dir_spread']:.2e} (within_sp={row['exp']['within_split']:.3f})")
    RES["electron_scale"]["m_scan"].append(row)

Mm_test = M_x16(0.05)
fn_exp = make_day(Mm_test, "exp")
for ql in (1e-2, 5e-2):
    wx = np.sort([a for a in np.angle(np.linalg.eigvals(fn_exp(ql * np.array([1.0, 0, 0]), g_ring2, 0.05))) if a > 0])
    wd = np.sort([a for a in np.angle(np.linalg.eigvals(fn_exp(ql * np.array([1.0, 1.0, 1.0])/math.sqrt(3), g_ring2, 0.05))) if a > 0])
    wm = np.sort([a for a in np.angle(np.linalg.eigvals(fn_exp(ql * np.array([-1.0, 1.0, 1.0])/math.sqrt(3), g_ring2, 0.05))) if a > 0])
    say(f"  exp higher-order |q|={ql}: max |w(xyz+++) - w(xyz-++)|={np.max(np.abs(wd-wm)):.3e}, |w(x) - w(xyz+++)|={np.max(np.abs(wx-wd)):.3e}")

(D / "out.txt").write_text("\n".join(OUT) + "\n")
json.dump(RES, open(D / "results.json", "w"), indent=1, default=str)
say(f"Done in {time.time() - T0:.1f}s")
