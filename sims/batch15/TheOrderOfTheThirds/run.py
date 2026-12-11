#!/usr/bin/env python3
"""B6 TheOrderOfTheThirds: 6 orders of the 3 hops on the lagged walk, O(|q|^2) dispersion,
cube symmetries, kept group, parity & order reversal, m -> 0 vs large m, and day-averages."""
import sys, json, itertools, collections, time, math
sys.dont_write_bytecode = True
ROOT = "<local-path>"
for p in ("sims/batch9", "sims/run1660", "sims/run1803"):
    sys.path.insert(0, ROOT + "/" + p)
import numpy as np
from pathlib import Path
import lib_batch9 as ln9
import lib1659 as LB
import lib03

D = Path(__file__).resolve().parent
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
T0 = time.time()

R = np.array(ln9.ROOTS, dtype=np.int64)
C = ln9.C8.astype(np.int64); I8 = np.eye(8, dtype=np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
W = ln9.W_MAT.astype(np.int64)
Widx = [IDX[tuple(int(x) for x in (W @ r))] for r in R]

C8o = ln9.word12(ln9.OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
Tm0 = np.rint(ln9.BASIS_INV12.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ ln9.BASIS_MAT12.T).astype(np.int64)
gv = Tm0[8, :8].copy()
GAIN = np.array([int(gv @ r) for r in R])

# Check how C8o (the E12 tick!) acts on the 4 link directions l_0..l_3!
# Remember l_0..l_3 are the last 4 nodes (simple roots 9..12 or LINKS_INT)
say("LINKS_INT:", [x.tolist() for x in ln9.LINKS_INT])
for li, lk in enumerate(ln9.LINKS_INT):
    lk2 = C8o @ lk
    matches = [j for j, x in enumerate(ln9.LINKS_INT) if (x == lk2).all() or (x == -lk2).all()]
    say(f"  C8o(link {li}) mod E8 = {lk2[8:].tolist()}, match={matches}")

seen = set(); rings = []
for i in range(240):
    if i in seen: continue
    o = [i]
    while Widx[o[-1]] != i: o.append(Widx[o[-1]])
    seen |= set(o); rings.append(o)
rg30 = [[int(GAIN[o[t % len(o)]]) for t in range(30)] for o in rings]

S8, Rev, X16 = LB.S8.real.astype(float), LB.Rev.real.astype(float), lib03.X16.real.astype(float)
Lq, Rq = LB.L, LB.R

def Fh(a, angle, G):
    return np.cos(angle / 2) * np.eye(4) - np.sin(angle / 2) * G[a]

def step_order(k, order, m):
    """order = (a, b, c) executed right-to-left: F_c(k_c) F_b(k_b) F_a(k_a) for A_, reversed for B_."""
    a, b, c = order
    k = np.asarray(k, float)
    AL = Fh(c, k[c], Lq) @ Fh(b, k[b], Lq) @ Fh(a, k[a], Lq)
    BL = Fh(a, k[a], Lq) @ Fh(b, k[b], Lq) @ Fh(c, k[c], Lq)
    UL = Rev @ LB.blk(AL, BL) @ S8
    AR = Fh(c, k[c], Rq) @ Fh(b, k[b], Rq) @ Fh(a, k[a], Rq)
    BR = Fh(a, k[a], Rq) @ Fh(b, k[b], Rq) @ Fh(c, k[c], Rq)
    UR = S8 @ (Rev @ LB.blk(AR, BR) @ S8) @ S8
    U16 = np.block([[UL, np.zeros((8, 8))], [np.zeros((8, 8)), UR]])
    return (np.cos(m) * np.eye(16) - 1j * np.sin(m) * X16) @ U16

def day_op(q, schedule, gains30, m):
    Wday = np.eye(16, dtype=complex)
    for t in range(30):
        order = schedule[t % len(schedule)]
        Wday = step_order(gains30[t] * np.asarray(q, float), order, m) @ Wday
    return Wday

def band_curvatures(schedule, gains30, m, qmag=1e-3):
    """Return O(|q|^2) curvature (omega(q) - omega(0))/q^2 on key directions for the 16 bands."""
    W0 = day_op([0,0,0], schedule, gains30, m)
    # Note at m > 0, eigenvalues of W0 are exp(+- i * 30 * m) (each 8-fold degenerate!).
    # Wait: let's diagonalize V^+ U_day(q) V inside the +1 and -1 (or +-30m) subspaces to get the exact 8 curvature eigenvalues!
    ev0, vec0 = np.linalg.eig(W0)
    ang0 = np.angle(ev0)
    # Pick +30*m subspace (valid when 0 < 30*m < pi, e.g. m=0.05 -> 1.5 rad)
    pos_idx = [i for i, a in enumerate(ang0) if a > 0]
    neg_idx = [i for i, a in enumerate(ang0) if a < 0]
    Vp, _ = np.linalg.qr(vec0[:, pos_idx]) if len(pos_idx) == 8 else (None, None)
    dirs = {
        "x": [1,0,0], "y": [0,1,0], "z": [0,0,1],
        "xy+": [1,1,0], "xy-": [1,-1,0],
        "xyz+++": [1,1,1], "xyz++-": [1,1,-1], "xyz+-+": [1,-1,1], "xyz-++": [-1,1,1],
    }
    out = {}
    for dname, dv in dirs.items():
        u = np.asarray(dv, float); u = u / np.linalg.norm(u)
        Wq = day_op(qmag * u, schedule, gains30, m)
        angq = np.sort(np.angle(np.linalg.eigvals(Wq)))
        # Match sorted positive eigenvalues vs 30*m:
        pos_q = np.sort([a for a in angq if a > 0]) if abs(30*m - round(30*m/(2*np.pi))*2*np.pi) > 1e-6 else np.sort(np.abs(angq))[8:]
        # Better: when 0 < 30*m < pi, all positive modes stay near +30*m; compute (pos_q - 30*m) / qmag^2!
        if 0 < 30*m < math.pi - 0.1:
            curvs = [round(float((a - 30*m) / (qmag**2)), 6) for a in pos_q]
        else:
            # Handle wrapping cleanly by tracking distance to exp(i*30*m):
            target = 30*m
            diffs = np.sort(np.angle(np.linalg.eigvals(Wq) * np.exp(-1j * target)))
            curvs = [round(float(x / (qmag**2)), 6) for x in sorted(diffs) if abs(x) < 0.2]
        out[dname] = curvs
    return out

# Pick representative non-zero-gain ring: ring 2 (L=10, nonzero gains) and ring 0 (L=30, Q/Qbar)
r_test = 2 # L=10, non-zero AB = (-6, 9)
g_test = rg30[r_test]
say(f"\nUsing ring {r_test} (L={len(rings[r_test])}, gains[:10]={g_test[:10]}), m=0.05 (30m=1.5)")

# === (a) All 6 orders (permutations of 0, 1, 2) ===
say("\n=== (a) 6 orders and cube symmetries ===")
ALL_ORDERS = list(itertools.permutations([0, 1, 2]))
# Build the 48 elements of O_h (signed 3x3 permutation matrices on (q_0, q_1, q_2))
Oh = []
for p in itertools.permutations(range(3)):
    for signs in itertools.product([-1, 1], repeat=3):
        M = np.zeros((3, 3), dtype=int)
        for i in range(3): M[i, p[i]] = signs[i]
        Oh.append((p, signs, M))

# Dense direction probe: 13 cube directions (axes + face diags + body diags) for exact O_h invariance test!
PROBE_DIRS = []
for i in range(3):
    v = [0,0,0]; v[i] = 1; PROBE_DIRS.append(v)
for i, j in itertools.combinations(range(3), 2):
    for s in (1, -1):
        v = [0,0,0]; v[i] = 1; v[j] = s; PROBE_DIRS.append(v)
for sx, sy, sz in [(1,1,1), (1,1,-1), (1,-1,1), (-1,1,1)]:
    PROBE_DIRS.append([sx, sy, sz])

def spec_signature(schedule, qv, m=0.05, qmag=1e-3):
    u = np.asarray(qv, float); u = u / np.linalg.norm(u)
    Wq = day_op(qmag * u, schedule, g_test, m)
    pos_q = np.sort([a for a in np.angle(np.linalg.eigvals(Wq)) if a > 0])
    return tuple(round(float((a - 30*m) / (qmag**2)), 5) for a in pos_q)

RES["part_a"] = {}
sigs_by_order = {}
for ord_p in ALL_ORDERS:
    bc = band_curvatures([ord_p], g_test, 0.05)
    sig_map = {tuple(v): spec_signature([ord_p], v) for v in PROBE_DIRS}
    sigs_by_order[ord_p] = sig_map
    # Find kept subgroup in O_h: M in O_h such that spectrum(M v) == spectrum(v) for all probe v
    kept = []
    for p, sg, M in Oh:
        ok = True
        for v in PROBE_DIRS:
            mv = (M @ np.asarray(v, int)).tolist()
            # normalize sign if mv not in PROBE_DIRS -> use -mv (check parity separately!)
            if tuple(mv) in sig_map:
                s_mv = sig_map[tuple(mv)]
            else:
                s_mv = spec_signature([ord_p], mv)
            if max(abs(a - b) for a, b in zip(s_mv, sig_map[tuple(v)])) > 1e-3:
                ok = False; break
        if ok: kept.append((p, sg, int(round(np.linalg.det(M)))))
    # Anisotropy metric: max |c(v1) - c(v2)| over all probe dirs
    all_specs = list(sig_map.values())
    aniso = max(max(abs(a - b) for a, b in zip(s1, s2)) for s1 in all_specs for s2 in all_specs)
    say(f"  order {ord_p}: |kept in Oh|={len(kept)} (det=+1: {sum(1 for x in kept if x[2]==1)}), aniso={aniso:.5f}, x={bc['x'][:4]} xyz+++={bc['xyz+++'][:4]} xyz++-={bc['xyz++-'][:4]}")
    RES["part_a"][str(ord_p)] = dict(kept_count=len(kept), kept_elems=[(list(x[0]), list(x[1]), x[2]) for x in kept],
                                     aniso=aniso, curv=bc)

# Check if all 6 orders are related by S_3 axis permutations in O_h!
base_ord = (0, 1, 2)
s3_rel = {}
for ord_p in ALL_ORDERS:
    rel = []
    for p, sg, M in Oh:
        ok = True
        for v in PROBE_DIRS:
            mv = (M @ np.asarray(v, int)).tolist()
            s_mv = spec_signature([ord_p], mv)
            if max(abs(a - b) for a, b in zip(s_mv, sigs_by_order[base_ord][tuple(v)])) > 1e-3:
                ok = False; break
        if ok: rel.append((p, sg))
    s3_rel[str(ord_p)] = [(list(x[0]), list(x[1])) for x in rel[:4]]
say("  Cube ops mapping (0,1,2) spectrum to each order (sample):", s3_rel)
RES["part_a_cube_maps"] = s3_rel

# === (b) Parity (q -> -q) and order reversal (0,1,2) <-> (2,1,0) ===
say("\n=== (b) Parity and order reversal at O(|q|^2) ===")
parity_diffs = {}
rev_diffs = {}
for v in PROBE_DIRS:
    sp_p = spec_signature([(0,1,2)], v)
    sp_m = spec_signature([(0,1,2)], [-x for x in v])
    sp_rev = spec_signature([(2,1,0)], v)
    parity_diffs[str(v)] = max(abs(a - b) for a, b in zip(sp_p, sp_m))
    rev_diffs[str(v)] = max(abs(a - b) for a, b in zip(sp_p, sp_rev))
say("  max |spec(012, q) - spec(012, -q)|:", max(parity_diffs.values()))
say("  max |spec(012, q) - spec(210, q)|:", max(rev_diffs.values()))
say("  Compare spec(012, xyz+++) vs spec(210, xyz+++):", spec_signature([(0,1,2)], [1,1,1]), "vs", spec_signature([(2,1,0)], [1,1,1]))
RES["part_b"] = dict(max_parity_diff=max(parity_diffs.values()), max_reversal_diff=max(rev_diffs.values()))

# === (c) Size of anisotropy vs mass m as m -> 0 and m grows ===
say("\n=== (c) Anisotropy vs mass m (m from 1e-4 to 0.08 on ring 2) ===")
RES["part_c"] = []
for m in (1e-4, 5e-4, 1e-3, 5e-3, 1e-2, 2e-2, 5e-2, 8e-2, 0.1):
    # Measure exact band curvatures (both raw d|omega|/dq^2 and mass-normalized d(omega^2)/dq^2 = 2*(30*m)*d|omega|/dq^2!)
    qmag = 1e-4
    W0 = day_op([0,0,0], [(0,1,2)], g_test, m)
    gap0 = 30 * m
    # Evaluate along x=[1,0,0], y=[0,1,0], xy+=[1,1,0], xyz+++=[1,1,1], xyz++-=[1,1,-1]
    res_m = {"m": m, "gap_day": gap0}
    curvs_dir = {}
    for dn, dv in [("x", [1,0,0]), ("y", [0,1,0]), ("xy+", [1,1,0]), ("xyz+++", [1,1,1]), ("xyz++-", [1,1,-1])]:
        u = np.asarray(dv, float); u = u / np.linalg.norm(u)
        Wq = day_op(qmag * u, [(0,1,2)], g_test, m)
        pos_q = np.sort([a for a in np.angle(np.linalg.eigvals(Wq)) if a > 0])
        c_lin = [(a - gap0) / (qmag**2) for a in pos_q]
        c_rel = [2 * gap0 * x for x in c_lin] # d(omega_day^2)/dq^2!
        curvs_dir[dn] = dict(lin_min=min(c_lin), lin_max=max(c_lin), w2_min=min(c_rel), w2_max=max(c_rel))
    # Splitting across bands at same q vs across directions:
    max_split_rel = max(v['w2_max'] - v['w2_min'] for v in curvs_dir.values())
    dir_spread_rel = max(v['w2_max'] for v in curvs_dir.values()) - min(v['w2_min'] for v in curvs_dir.values())
    mean_w2 = np.mean([0.5*(v['w2_max']+v['w2_min']) for v in curvs_dir.values()])
    say(f"  m={m:7.4f} (30m={gap0:6.4f}): mean d(w^2)/dq^2={mean_w2:8.3f}, dir_spread={dir_spread_rel:7.4f}, frac_aniso={dir_spread_rel/mean_w2:.6f}, xyz+++={curvs_dir['xyz+++']['w2_min']:.3f}..{curvs_dir['xyz+++']['w2_max']:.3f}")
    res_m.update(mean_w2=float(mean_w2), dir_spread=float(dir_spread_rel), frac_aniso=float(dir_spread_rel / mean_w2), dirs=curvs_dir)
    RES["part_c"].append(res_m)

# === (d) Day-average over tick-permuted hop orders ===
say("\n=== (d) Day-averaged hop orders over the 30-tick day ===")
SCHEDULES = [
    ("fixed_(012)", [(0,1,2)]),
    ("cyclic_3", [(0,1,2), (1,2,0), (2,0,1)]),
    ("alt_rev_2", [(0,1,2), (2,1,0)]),
    ("all_6_S3", ALL_ORDERS),
    ("T_cyclic_on_gains?", [(0,1,2), (1,2,0), (2,0,1), (2,1,0), (0,2,1), (1,0,2)]),
]
RES["part_d"] = {}
for sname, sched in SCHEDULES:
    sig_map = {tuple(v): spec_signature(sched, v, m=0.05) for v in PROBE_DIRS}
    all_specs = list(sig_map.values())
    dir_spread = max(max(abs(a - b) for a, b in zip(s1, s2)) for s1 in all_specs for s2 in all_specs)
    within_split = max(max(s) - min(s) for s in all_specs)
    say(f"  [{sname:20}]: dir_spread={dir_spread:.6e}, within_band_split={within_split:.6e}, x={sig_map[(1,0,0)][:2]}, xyz+++={sig_map[(1,1,1)][:2]}, xyz++-={sig_map[(1,1,-1)][:2]}")
    RES["part_d"][sname] = dict(dir_spread=float(dir_spread), within_split=float(within_split),
                                x=list(sig_map[(1,0,0)]), xy=list(sig_map[(1,1,0)]), xyz_ppp=list(sig_map[(1,1,1)]), xyz_ppm=list(sig_map[(1,1,-1)]))

# Also check across ALL 23 rings for cyclic_3, alt_rev_2, and all_6_S3!
say("\n  Checking isotropy across ALL 23 rings (m=0.05):")
ring_spreads = {}
for sname, sched in [("fixed_(012)", [(0,1,2)]), ("cyclic_3", [(0,1,2),(1,2,0),(2,0,1)]), ("alt_rev_2", [(0,1,2),(2,1,0)]), ("all_6_S3", ALL_ORDERS)]:
    worst = 0.0
    for ri in range(len(rings)):
        g30 = rg30[ri]
        s_x = np.sort([a for a in np.angle(np.linalg.eigvals(day_op([1e-3,0,0], sched, g30, 0.05))) if a > 0])
        s_d = np.sort([a for a in np.angle(np.linalg.eigvals(day_op(np.array([1,1,1])*1e-3/np.sqrt(3), sched, g30, 0.05))) if a > 0])
        sp = float(np.max(np.abs((s_x - s_d) / 1e-6)))
        if sp > worst: worst = sp
    ring_spreads[sname] = worst
    say(f"    {sname:15}: worst |c_x - c_xyz| across all 23 rings = {worst:.6e}")
RES["part_d_all_rings"] = ring_spreads

json.dump(RES, open(D / "results.json", "w"), indent=1, default=str)
(D / "out.txt").write_text("\n".join(OUT) + "\n")
say(f"Done in {time.time()-T0:.1f}s")
