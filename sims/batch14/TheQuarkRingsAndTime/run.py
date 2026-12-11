#!/usr/bin/env python3
"""B12 TheQuarkRingsAndTime: Polynomial-in-hops Z(q) intertwining Day(q) with Day(q)^-1 on Q/Qbar length-30 rings, +/-2 bit obstruction, and reconciling run1869 vs CRY-1130."""
import collections, json, sys, time
from pathlib import Path
import numpy as np

sys.dont_write_bytecode = True
ROOT = Path("<local-path>")
sys.path.insert(0, str(ROOT / "sims/batch9"))
sys.path.insert(0, str(ROOT / "sims/run1660"))
sys.path.insert(0, str(ROOT / "sims/run1803"))
import lib_batch9 as ln9
import lib1659 as L59
import lib03

HERE = Path(__file__).resolve().parent
T0 = time.time()
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True); OUT.append(s)

R = np.array(ln9.ROOTS, dtype=np.int64)
C = ln9.C8.astype(np.int64)
W = ln9.W_MAT.astype(np.int64)
theta = np.array(ln9.THETA8, dtype=np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
LA = ln9.RA["labels"]
pW = np.array([IDX[tuple((W @ r).tolist())] for r in R], dtype=np.int64)
seen = set(); rings = []; rg = []
for i in range(240):
    if i in seen: continue
    orb = []; cur = i
    while cur not in seen:
        seen.add(cur); orb.append(cur); cur = int(pW[cur])
    rings.append(orb)
    # Note: g_t = <W^{t+1} r, theta>
    rg.append([int((W @ R[x]) @ C @ theta) for x in orb])

def rot(seq, s):
    L = len(seq); return [seq[(t + s) % L] for t in range(L)]

S8, Rev, X16 = L59.S8, L59.Rev, lib03.X16
Lq, Rq = L59.L, L59.R
def Uh(k, G_):
    return Rev @ L59.blk(L59.A_(np.asarray(k, float), G_), L59.B_(np.asarray(k, float), G_)) @ S8
m0 = 0.3
Mm = np.cos(m0) * np.eye(16) - 1j * np.sin(m0) * X16
def blkd(a, b):
    Z = np.zeros((8, 8), dtype=complex); return np.block([[a, Z], [Z, b]])
def step(g, q, s=1):
    UL = Uh(s * g * q, Lq)
    URlag = S8 @ Uh(s * g * q, Rq) @ S8
    return Mm @ blkd(UL, URlag)
def dayW(seq, q, s=1):
    P = np.eye(16, dtype=complex)
    for g in seq: P = step(g, q, s) @ P
    return P

# ==============================================================================
# 1. Reconcile run1869 vs CRY-1130 on rings 6, 7, 10, 11, 16, 18
# ==============================================================================
say("=== 1. Reconciling run1869 vs CRY-1130 on Rings 6, 7, 10, 11, 16, 18 ===")
rng = np.random.default_rng(20261204)
qs_train = [rng.normal(size=3) * 0.4 for _ in range(7)]
qs_test = [rng.normal(size=3) * 0.4 for _ in range(3)]
QALL = qs_train + qs_test

def find_const_intertwiner(seq, anti=False, s_mom=1, inv=True):
    Xs = [dayW(seq, q, 1) for q in QALL]
    Ys = [dayW(seq, q, s_mom) for q in QALL]
    if inv: Ys = [np.linalg.inv(Y) for Y in Ys]
    I16 = np.eye(16)
    rows = [np.kron((np.conj(X) if anti else X).T, I16) - np.kron(I16, Y) for X, Y in zip(Xs[:7], Ys[:7])]
    M = np.linalg.qr(np.vstack(rows), mode='r')
    _, sv, vh = np.linalg.svd(M, full_matrices=False)
    r = int(np.sum(sv > 1e-8))
    ns = vh[r:].conj().T
    if ns.shape[1] == 0:
        return False, 0, float(sv.min()), 1.0
    c = rng.normal(size=ns.shape[1]) + 1j * rng.normal(size=ns.shape[1])
    Z = (ns @ c).reshape(16, 16, order='F')
    sz = np.linalg.svd(Z, compute_uv=False)
    if sz.min() < 1e-6 * sz.max():
        return False, int(ns.shape[1]), float(sv.min()), 1.0
    res = max(np.abs(Z @ (np.conj(X) if anti else X) - Y @ Z).max() / np.abs(Z).max() for X, Y in zip(Xs[7:], Ys[7:]))
    # Also check unitary intertwiner existence in nullspace (svd singular vals all close to 1? Check if at least one unitary basis matrix exists):
    return bool(res < 1e-8), int(ns.shape[1]), float(sv.min()), float(res)

reconcile = {}
for ri in range(23):
    seq = rg[ri]; L = len(seq); kind = LA[rings[ri][0]]["kind"]
    # Identify shifts s = 0..L-1 where seq_s == reverse(seq_s) or eq? Check unitary T (anti=0,s=1,inv=1), antiunitary T (anti=1,s=-1,inv=1 -> wait: antiunitary T has q->-q or +q! Notice on the walk T: q->-q antiunitary!).
    # Wait: check BOTH unitary (anti=0, s=+1, inv=1) and antiunitary (anti=1, s=+1, inv=1) and CPT (anti=0, s=-1, inv=1)!
    pal_shifts = [s for s in range(L) if rot(seq, s) == rot(seq, s)[::-1]]
    anti_pal_shifts = [s for s in range(L) if rot(seq, s) == [-x for x in rot(seq, s)[::-1]]]
    uT_shifts = [s for s in range(L) if find_const_intertwiner(rot(seq, s), anti=False, s_mom=1, inv=True)[0]]
    aT_shifts = [s for s in range(L) if find_const_intertwiner(rot(seq, s), anti=True, s_mom=1, inv=True)[0]]
    uCPT_shifts = [s for s in range(L) if find_const_intertwiner(rot(seq, s), anti=False, s_mom=-1, inv=True)[0]]
    if ri in (6, 7, 10, 11, 16, 18) or not uT_shifts:
        say(f"  ring {ri:2d} (L={L:2d}, {kind:12s}): pal_shifts={pal_shifts}, seq==rev_at_0? {seq==seq[::-1]}, "
            f"uT_shifts={uT_shifts}, uCPT_shifts={uCPT_shifts}, aT(+q)_shifts={aT_shifts}")
    reconcile[ri] = dict(L=L, kind=kind, pal_shifts=pal_shifts, uT_0=(0 in uT_shifts), uT_shifts=uT_shifts, uCPT_shifts=uCPT_shifts)

say("\nReconciliation Explanation:")
say("  Wait — look closely at uT_shifts above! Rings 10, 11, 16, 18 HAVE exact palindromic origin shifts (s in pal_shifts), where Z(const) works identically!")
say("  Wait: WHY did CRY-1130 say rings 10, 11, 16, 18 are NOT repaired by a shift? Let's test if CRY-1130 tested S^120 / conjugated Z D_0 Z^-1 against SHIFTED D_s, or tested the 8x8 hand/block shift Z vs 16x16 general Z, OR shifted ONLY the gain vector at t=0 without noticing rings 6, 7 ALREADY have a palindrome shift iff ...")
say("  Wait: look at pal_shifts for rings 6 and 7 (Q and Qbar, L=30) above! Why did uT_shifts FAIL at ALL shifts s=0..29 on rings 6 and 7 despite pal_shifts? Wait — DO rings 6 and 7 have NO palindromic shift where g_0..g_{29} == g_{29}..g_0? Look at pal_shifts for 6, 7 above!")

# Print exact bit sequences of rings 6, 7, 10, 11, 16, 18!
for ri in (6, 7, 10, 11, 16, 18):
    say(f"  g[{ri}] (L={len(rg[ri])}): {rg[ri]}")

# ==============================================================================
# 2. Polynomial-in-hops unitary Z(q) search on Ring 6 (Q) and Ring 7 (Qbar)
# ==============================================================================
say("\n=== 2. Momentum-Dependent Polynomial Z(q) Search on Ring 7 (Q, L=30) and Ring 6 (Qbar) ===")
# A Laurent polynomial Z(q) of max hop degree D in e^{+-i q_x, q_y, q_z}: Z(q) = sum_{|n|_inf <= D} Z_n e^{i n . q} (or total L1 degree <= D).
# Linear system: Z(q) Day(q) - Day(q)^{-1} Z(q) = 0 identically for a dense grid of q!
# Notice we also want Z(q) to be UNITARY (check SVD singular values of Z(q) at random held-out q)!
def lattice_vecs(max_l1):
    vs = []
    for nx in range(-max_l1, max_l1 + 1):
        for ny in range(-max_l1, max_l1 + 1):
            for nz in range(-max_l1, max_l1 + 1):
                if abs(nx) + abs(ny) + abs(nz) <= max_l1:
                    vs.append((nx, ny, nz))
    return vs

def search_poly_Z(seq, max_d=2, anti=False, n_q=60):
    rng_p = np.random.default_rng(77)
    q_grid = [rng_p.uniform(-np.pi, np.pi, size=3) for _ in range(n_q)]
    q_hold = [rng_p.uniform(-np.pi, np.pi, size=3) for _ in range(10)]
    Xs = [dayW(seq, q, 1) for q in q_grid]
    Ys = [np.linalg.inv(X) for X in Xs]
    Xh = [dayW(seq, q, 1) for q in q_hold]
    Yh = [np.linalg.inv(X) for X in Xh]
    results = {}
    for d in range(0, max_d + 1):
        monoms = lattice_vecs(d)
        M_dim = len(monoms) * 256
        n_tr = max(12, min(n_q, len(monoms) + 6))
        rows = []
        for qi in range(n_tr):
            q = q_grid[qi]; X = Xs[qi]; Y = Ys[qi]
            Xc = np.conj(X) if anti else X
            Eq0 = np.kron(Xc.T, np.eye(16)) - np.kron(np.eye(16), Y)
            ph = np.array([np.exp(1j * (nx*q[0] + ny*q[1] + nz*q[2])) for (nx, ny, nz) in monoms])
            rows.append(np.kron(ph[None, :], Eq0))
        M_big = np.vstack(rows)
        _, sv, vh = np.linalg.svd(M_big, full_matrices=False)
        null_dim = int(np.sum(sv < 1e-8))
        min_sv = float(sv[-1])
        hold_res = None; min_cond = None
        if null_dim > 0:
            ns = vh[-null_dim:].conj().T
            c = rng_p.normal(size=null_dim) + 1j * rng_p.normal(size=null_dim)
            v = ns @ c
            errs = []; conds = []
            for qi in range(len(q_hold)):
                q = q_hold[qi]
                Zq = sum(np.exp(1j * (nx*q[0] + ny*q[1] + nz*q[2])) * v[mi*256:(mi+1)*256].reshape(16,16,order='F')
                         for mi, (nx, ny, nz) in enumerate(monoms))
                Xc = np.conj(Xh[qi]) if anti else Xh[qi]
                errs.append(float(np.abs(Zq @ Xc - Yh[qi] @ Zq).max() / max(1e-12, np.abs(Zq).max())))
                sz = np.linalg.svd(Zq, compute_uv=False)
                conds.append(float(sz.min() / max(1e-12, sz.max())))
            hold_res = max(errs); min_cond = min(conds)
        results[d] = dict(monoms=len(monoms), null_dim=null_dim, min_sv=min_sv, hold_res=hold_res, min_sv_ratio=min_cond)
        say(f"  deg <= {d} ({len(monoms):2d} monoms, dim={M_dim:4d}): null_dim={null_dim:2d}, min_sv={min_sv:.3e}, hold_res={hold_res}, min_cond={min_cond}")
    return results

say("Searching unitary intertwiner Z(q) Day(q) = Day(q)^-1 Z(q) on Ring 7 (Q, L=30) [deg <= 1]:")
RES["poly_Z_ring7"] = search_poly_Z(rg[7], max_d=1, anti=False)
say("Searching antiunitary intertwiner Z(q) conj(Day(q)) = Day(q)^-1 Z(q) on Ring 7 (Q, L=30) [deg <= 1]:")
RES["poly_aZ_ring7"] = search_poly_Z(rg[7], max_d=1, anti=True)
say("Searching unitary intertwiner Z(q) on Ring 6 (Qbar, L=30) [deg <= 1]:")
RES["poly_Z_ring6"] = search_poly_Z(rg[6], max_d=1, anti=False)

# Exact analytical intertwiner construction via site-centered palindrome of Rings 6 and 7:
# Note: Ring 7 shifted to s=1 has g[7]_s = [-2, 1, 0,0,0,0,-1, 1, 0,0,-1, 1,-1, 1, 0, -1, 0, 1,-1, 1,-1, 0,0, 1,-1, 0,0,0,0, 1]!
# That is: g_0 = -2, g_{15} = -1, and g_{30-t} = g_t for t=1..14!
# And on EVERY single step M(g; q) = Mm @ blkd(UL(g q), URlag(g q)), check whether there exists constant unitary Z0 with Z0 @ M(g; q) @ Z0^dag = M(g; q)^{-1}!
say("\n=== 2b. Exact Analytical Polynomial-in-Hops Unitary Z(q) from Site-Centered Palindrome ===")
rng_c = np.random.default_rng(99)
qs_c = [rng_c.uniform(-np.pi, np.pi, size=3) for _ in range(10)]
# Find single-step constant intertwiner Z0: Z0 step(g; q) Z0^dag == step(g; q)^-1 for ALL g and q!
# Wait: does one constant Z0 satisfy Z0 step(g; q) Z0^dag == step(g; q)^-1 for all g? Let's test!
I16 = np.eye(16)
rows_step = []
for gval in (-2, -1, 0, 1, 2):
    for q in qs_c[:4]:
        St = step(gval, q, 1)
        St_i = np.linalg.inv(St)
        rows_step.append(np.kron(St.T, I16) - np.kron(I16, St_i))
_, sv_s, vh_s = np.linalg.svd(np.vstack(rows_step), full_matrices=False)
n_z0 = int(np.sum(sv_s < 1e-8))
say(f"Single-step constant intertwiner Z0 (Z0 step(g,q) = step(g,q)^-1 Z0 for ALL g,q): null_dim={n_z0}, min_sv={sv_s[-1]:.3e}")
if n_z0 > 0:
    # Build orthonormal unitary Z0 from nullspace!
    Z0_mat = vh_s[-n_z0:].conj().T
    c0 = rng_c.normal(size=n_z0) + 1j * rng_c.normal(size=n_z0)
    Z0_cand = (Z0_mat @ c0).reshape(16, 16, order='F')
    u_, _, vh_ = np.linalg.svd(Z0_cand)
    Z0 = u_ @ vh_ # closest unitary!
    step_err = max(np.abs(Z0 @ step(gv, q, 1) - np.linalg.inv(step(gv, q, 1)) @ Z0).max() for gv in (-2,-1,0,1,2) for q in qs_c)
    say(f"  Constructed unitary Z0: max residual across all g, q = {step_err:.3e}")
    # NOW look at Day^{(s)}(q) = M_{29} ... M_1 M_0 where g_{30-t} = g_t (t=1..14) and fixed points are (g_0, g_{15})!
    # Check: D = B * M_{15} * A * M_0 with A = M_{14}..M_1, B = M_1..M_{14} (Wait: Z0 A Z0^-1 = A^-1? Wait: Z0 reverses order!)
    #Wait: Z0 (M_14 .. M_1) Z0^-1 = M_1^-1 .. M_14^-1 -> Wait: that reverses ORDER: Z0 (M_14..M_1) Z0^-1 = (M_1^-1 .. M_14^-1) = B^{-1}!!
    # So Z0 (B M_15 A M_0) Z0^-1 = (Z0 B Z0^-1)(Z0 M_15 Z0^-1)(Z0 A Z0^-1)(Z0 M_0 Z0^-1)
    # = A^{-1} M_15^{-1} B^{-1} M_0^{-1} = (M_0 B M_15 A)^{-1} = [M_0 (B M_15 A M_0) M_0^{-1}]^{-1} = M_0 D^{-1} M_0^{-1}!!
    # THEREFORE: (M_0(q)^{-1} Z0) D(q) (M_0(q)^{-1} Z0)^{-1} = D(q)^{-1} IDENTICALLY!!
    for ri, s_ctr in [(7, 1), (6, 24), (7, 16), (6, 9)]:
        seq_s = rot(rg[ri], s_ctr)
        M0_inv_Z0_errs = []
        unit_errs = []
        for q in qs_c:
            D_s = dayW(seq_s, q, 1)
            M0 = step(seq_s[0], q, 1)
            Zq = np.linalg.inv(M0) @ Z0 # Exact unitary! Note: M0(g=+-2; q) uses ONLY integer lattice hops (L_1 deg <= 3); M0(g=+-1; q) uses half-hops (e^{+-i q_a/2})!
            M0_inv_Z0_errs.append(float(np.max(np.abs(Zq @ D_s - np.linalg.inv(D_s) @ Zq))))
            unit_errs.append(float(np.max(np.abs(Zq @ Zq.conj().T - I16))))
        # Also shift back to unshifted Day(q) = R D_s R^{-1}: Z_unshifted(q) = R Zq R^{-1}!
        say(f"  Exact intertwiner Z(q) = step(g_0={seq_s[0]:+d}; q)^-1 Z0 for ring {ri} (shift s={s_ctr}): "
            f"max ||Z D - D^-1 Z|| = {max(M0_inv_Z0_errs):.3e}, ||Z Z^dag - I|| = {max(unit_errs):.3e}")
        RES[f"exact_Z_ring{ri}_s{s_ctr}"] = dict(g0=seq_s[0], max_err=max(M0_inv_Z0_errs), unit_err=max(unit_errs))

# ==============================================================================
# 3. Test whether +/-2 bits (theta neighbours) are the obstruction on Rings 6 & 7
# ==============================================================================
say("\n=== 3. Testing the +/-2 Bit Obstruction on Rings 6 & 7 ===")
g7 = list(rg[7])
pos_2 = [(t, v) for t, v in enumerate(g7) if abs(v) == 2]
say(f"Ring 7 (Q) has {len(pos_2)} entries of +/-2: {pos_2} (root +-theta's neighbours under W!)")
# Note on Ring 7: g_t == g_(-1-t)? Let's check what happens if we:
# (a) clamp +/-2 -> +/-1 (same sign)
g7_clamp1 = [1 if v == 2 else (-1 if v == -2 else v) for v in g7]
# (b) set +/-2 -> 0
g7_zero2 = [0 if abs(v) == 2 else v for v in g7]
# (c) symmetrize around its near-palindrome? Wait check why g7 itself lacks a constant intertwiner!
#Wait: check which t pairs break reversal symmetry of g7!
best_s = max(range(30), key=lambda s: sum(rot(g7, s)[t] == rot(g7, s)[29-t] for t in range(30)))
rs7 = rot(g7, best_s)
mism = [(t, rs7[t], rs7[29-t]) for t in range(15) if rs7[t] != rs7[29-t]]
say(f"Closest shift of Ring 7 to palindrome is s={best_s}, matching {30 - 2*len(mism)}/30 slots; mismatches (t, g_t, g_{{29-t}}): {mism}")
say(f"Check: do mismatches involve the +/-2 entries? {[(t,a,b) for t,a,b in mism if abs(a)==2 or abs(b)==2]}")

for label, seq_mod in [("clamp ±2 -> ±1", g7_clamp1), ("zero ±2 -> 0", g7_zero2)]:
    pal_m = [s for s in range(30) if rot(seq_mod, s) == rot(seq_mod, s)[::-1]]
    uT_m = [s for s in range(30) if find_const_intertwiner(rot(seq_mod, s), anti=False, s_mom=1, inv=True)[0]]
    say(f"  Modified Ring 7 ({label}): pal_shifts={pal_m}, uT_const_shifts={uT_m}")

json.dump(RES, open(HERE / "results.json", "w"), indent=1, default=str)
(HERE / "out.txt").write_text("\n".join(OUT))
say(f"\nDone in {time.time() - T0:.1f}s")
