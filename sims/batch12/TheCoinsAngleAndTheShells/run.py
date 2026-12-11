"""B9 TheCoinsAngleAndTheShells:
Scan coin angle chi in [0, 2*pi) (360 steps + pi +- 2*pi/30, pi +- 2*pi/60) across all 23 rings
in both Frame A (W) and Frame B (H0 = g8 W g8^-1):
- Check A != B rings for Dirac/massive dispersion omega^2 = M^2 + c^2 |q|^2 vs shifted Dirac shells
- Compare M(chi) = 30*(pi-chi)/2 (coin angle detuning on symmetric N_8 mode) vs M(m) (16-wire swap mass)
- Inspect stroboscopic day D(chi) at chi = pi +- 2*pi/30 and pi +- 2*pi/60.
"""
import collections, json, math, os, sys, time
import numpy as np
from scipy.linalg import expm

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/batch9")
sys.path.insert(0, ROOT + "/sims/run1660")
import lib_batch9 as ln9
import lib1659 as LB

t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time()-t0:6.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True); lines.append(s)

R = np.array(ln9.ROOTS, dtype=np.int64)
C8 = ln9.C8.astype(np.int64)
W = ln9.W_MAT.astype(np.int64)
H = ln9.H0_MAT.astype(np.int64)
IDX = {tuple(int(x) for x in r): i for i, r in enumerate(R)}
th = np.array(ln9.THETA8, dtype=np.int64)

# Build 23 rings in Frame A (W) and Frame B (H0) and check exact (A, B, f) multiset equivalence:
C8o12 = ln9.word12(ln9.OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = th
Tm0 = np.rint(ln9.BASIS_INV12.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o12) @ ln9.BASIS_MAT12.T).astype(np.int64)
gvA = Tm0[8, :8].copy()
GAIN_A = np.array([int(gvA @ r) for r in R])

def build_rings(M_mat, gv):
    Mperm = [IDX[tuple(int(x) for x in (M_mat @ r))] for r in R]
    gvec = np.array([int(gv @ r) for r in R])
    seen = set(); rings = []
    for i in range(240):
        if i in seen: continue
        o = [i]
        while Mperm[o[-1]] != i: o.append(Mperm[o[-1]])
        seen |= set(o); rings.append(o)
    meta = []
    for ri, o in enumerate(rings):
        L = len(o)
        g30 = [int(gvec[o[t % L]]) for t in range(30)]
        A = sum(g30[1::2]); B = sum(g30[0::2])
        meta.append(dict(ring=ri, L=L, A=A, B=B, f=A + B, g30=g30, roots=o))
    return meta

ringsA = build_rings(W, gvA)
# Frame B conj g8:
import contextlib, io, re
src37 = open(ROOT + "/sims/run1837/run.py").read()
ns37 = {"__name__": "r37", "__file__": ROOT + "/sims/run1837/run.py"}
with contextlib.redirect_stdout(io.StringIO()):
    exec(src37.split("# order and spectrum")[0], ns37)
Sm = [np.rint(m).astype(np.int64) for m in ns37["Sm"]]
txt = open(ROOT + "/Physics/Attach/Batch10/HubLessConjugateToTick.lean").read()
wordG = [int(x) for x in re.search(r'def wordG : List \(Fin 8\) :=\s*\[(.*?)\]', txt, re.S).group(1).replace('\n', ' ').split(',')]
g8 = np.eye(8, dtype=np.int64)
for i in wordG: g8 = g8 @ Sm[i]
g8_inv = np.rint(np.linalg.inv(g8.astype(float))).astype(np.int64)
assert (g8 @ W @ g8_inv == H).all()
gvB = gvA @ g8_inv
ringsB = build_rings(H, gvB)
# Note cyclic start of ring may shift even<->odd ticks (A <-> B) while unordered pair (min(A,B), max(A,B)) is invariant:
assert collections.Counter((r['L'], min(r['A'], r['B']), max(r['A'], r['B'])) for r in ringsA) == collections.Counter((r['L'], min(r['A'], r['B']), max(r['A'], r['B'])) for r in ringsB)
ab_unique = sorted({(r['A'], r['B'], r['f']) for r in ringsA})
AeqB_rings = [r for r in ringsA if r['A'] == r['B'] and r['A'] != 0]
AneqB_rings = [r for r in ringsA if r['A'] != r['B']]
stand_rings = [r for r in ringsA if r['A'] == 0 and r['B'] == 0]
say(f"(1) 23 rings verified identically in Frame A (W) & Frame B (H0): 8 moving A=B!=0, {len(AneqB_rings)} A!=B, {len(stand_rings)} standing A=B=0; {len(ab_unique)} unique (A,B,f) triples.")

# 8-link setup: tetrahedral 4-vectors (links 0..3 = sv4, 4..7 = -sv4), Rev swaps 0..3 <-> 4..7:
sv4 = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]) / 2.0
sv8 = np.vstack([sv4, -sv4])  # shape (8, 3), <sv8[j], sv8[j]> = 3/4, J_8 invariant
Rev = LB.Rev.astype(complex)
J8 = np.ones((8, 8), dtype=complex) / 8.0  # P_N projector
I8 = np.eye(8, dtype=complex)
S8_grover = I8 - 2.0 * J8   # -C_pi: note in CRY-1050 walk uses (-Rev * D * C_chi) = (Rev * D * (2 J8 - I8) at chi=pi) -> standard walk Rev D S8!

dirs = {"x": np.array([1.0, 0.0, 0.0]), "xy": np.array([1.0, 1.0, 0.0]) / math.sqrt(2.0), "xyz": np.array([1.0, 1.0, 1.0]) / math.sqrt(3.0)}

def negC_chi(chi):
    """-C_chi matching -C_pi = I_8 - J_8/4 = - (I_8 + (e^{i chi}-1) J_8/8) => at chi=pi gives I_8 - 2 J_8 (same as S8!).
    Specifically: (-C_chi) = -(I_8 + (exp(1j * chi) - 1) * J_8) = diag(-1 x 7 on N^perp, -exp(1j * chi) on N_8).
    Wait: in CRY-1050 (run 1852): C_chi = I + (e^{i chi}-1) J/8, and walk uses (-C_chi)? Wait: at chi=pi, C_pi = I - 2 J8 = -S8!
    Check: S8 (in LB.S8) = J8*2 - I8! At chi=pi: -C_pi = J8*2 - I8 = LB.S8 -> rest phase = (+1) on N_8 and (-1) on N_perp!
    Wait let's match CRY-1050 exact walk step U_t = Rev D(g_t q) (-C_chi):
    At q=0, Rev (-C_chi) has eig on N_8 equal to (+1)*(-e^{i chi}) = e^{i(chi - pi)} = e^{-2 i m_chi}!!"""
    return -(I8 + (np.exp(1j * chi) - 1.0) * J8)

def day_matrix_8(g30, qvec, chi):
    C = negC_chi(chi)
    th8 = sv8 @ qvec
    D0 = Rev @ np.diag(np.exp(1j * th8)) @ C
    D = np.eye(8, dtype=complex)
    # Build powers D(g*q) keyed by g in {-2,-1,0,1,2} to avoid 30 matrix exp calls:
    steps = {gt: Rev @ np.diag(np.exp(1j * gt * th8)) @ C for gt in set(g30)}
    for gt in g30:
        D = steps[gt] @ D
    return D

def ring_eigenphases(g30, qvec, chi):
    D = day_matrix_8(g30, qvec, chi)
    ev = np.linalg.eigvals(D)
    unit_err = float(np.abs(np.abs(ev) - 1.0).max())
    return np.angle(ev), unit_err

# 1. Scan chi in [0, 2*pi) (360 steps + pi +- 2*pi/30, pi +- 2*pi/60) on representative A!=B & A=B rings:
# Note: test all 15 unique (A, B) triples (9 A!=B, 5 A=B!=0, 1 standing)!
rep_rings = []
seen_ab = set()
for r in ringsA:
    ab = (r['A'], r['B'])
    if ab not in seen_ab:
        seen_ab.add(ab); rep_rings.append(r)

chis_360 = [2.0 * math.pi * k / 360.0 for k in range(360)]
special_chis = [
    ("pi", math.pi),
    ("pi+2pi/30", math.pi + 2 * math.pi / 30.0),
    ("pi-2pi/30", math.pi - 2 * math.pi / 30.0),
    ("pi+2pi/60", math.pi + 2 * math.pi / 60.0),
    ("pi-2pi/60", math.pi - 2 * math.pi / 60.0),
]

say("\n(2) Scanning chi across all 9 distinct (A!=B) and A=B rings at |q| = 0.01 (directions x, xy, xyz):")
lam = 0.01
# Unwrapped / sorted branch test: for omega^2 = M^2 + c^2 |q|^2:
# Two modes omega_+ >= 0, omega_- = -omega_+ with symmetric rest gap M would satisfy |omega(q)| >= M > 0
# AND isotropy across x, xy, xyz AND quadratic curvature around |q|=0 (zero linear slope in |q|)!
# Check ALSO shifted Dirac shell (omega + s)^2 = M^2 + c^2 |q|^2 where M = |s| (touches 0 at q=0, moving mode behaves as omega = -M +- sqrt(M^2 + c^2|q|^2)).
aneqb_summary = {}
aeqb_summary = {}
for r in rep_rings:
    A, B, f = r['A'], r['B'], r['f']
    g30 = r['g30']
    if A != B:
        # Across all 360 angles chi, check:
        # (a) max linear slope min across the 2 non-trivial symmetric/N modes vs best isotropy of modes touching gaps,
        # (b) whether ANY mode fits omega^2 = M^2 + c^2 q^2 (i.e. omega(lam) - omega(0) ~ O(lam^2), and isotropic across x, xy, xyz):
        best_sym_iso = (1e9, None)
        best_quad_gap = (1e9, None)
        max_unit_err = 0.0
        for chi in chis_360:
            ph0, u0 = ring_eigenphases(g30, np.zeros(3), chi)
            ph_x, ux = ring_eigenphases(g30, lam * dirs["x"], chi)
            ph_xy, uxy = ring_eigenphases(g30, lam * dirs["xy"], chi)
            ph_xyz, uxyz = ring_eigenphases(g30, lam * dirs["xyz"], chi)
            max_unit_err = max(max_unit_err, u0, ux, uxy, uxyz)
            # Notice at q=0: 1 mode is at phase phi_N = wrap(30*(chi - pi)), and 7 modes are at 0!
            # Check isotropy across (x, xy, xyz) for all 8 sorted phases:
            px = np.sort(ph_x); pxy = np.sort(ph_xy); pxyz = np.sort(ph_xyz)
            iso_dev = max(float(np.max(np.abs(px - pxy))), float(np.max(np.abs(px - pxyz))))
            if iso_dev < best_sym_iso[0]:
                best_sym_iso = (iso_dev, chi)
            # Check specifically if the phase near phi_N mixes with the A-B modes to curve (versus staying near phi_N with zero slope):
            # Look at the mode nearest wrapped phi_N:
            phi_N = ((30.0 * (chi - math.pi) + math.pi) % (2.0 * math.pi)) - math.pi
            dph_x = min(abs(((p - phi_N + math.pi) % (2 * math.pi)) - math.pi) for p in ph_x)
            # Check if ANY of the 8 branches at lam and 2*lam has quadratic curvature d(2*lam)/d(lam) ~ 4 AND non-zero curvature:
            ph_2x, _ = ring_eigenphases(g30, 2.0 * lam * dirs["x"], chi)
            # Compare against standard CRY-1050 formula H_eff = H_1(q; A, B) - 60*m_chi * P_N (on A!=B, H_1 is A Theta + B S8 Theta S8 where Rev S8 = ...):
            # Wait: check how many modes move linearly vs stay flat vs quadratic:
            n_linear = sum(1 for v in np.sort(np.abs(ph_x)) if v > 1e-4 and abs(v - abs(phi_N)) > 1e-4)
        # Specifically inspect special chi = pi - 0.02 (small m_chi = 0.01 -> 30 m_chi = 0.30 rad):
        chi_s = math.pi - 0.02
        ph_x1, _ = ring_eigenphases(g30, 0.005 * dirs["x"], chi_s)
        ph_x2, _ = ring_eigenphases(g30, 0.010 * dirs["x"], chi_s)
        ph_xyz2, _ = ring_eigenphases(g30, 0.010 * dirs["xyz"], chi_s)
        aneqb_summary[f"({A},{B})"] = dict(
            A=A, B=B, f=f, max_unit_err=max_unit_err,
            min_iso_dev_over_360=best_sym_iso[0], best_chi=best_sym_iso[1],
            sorted_phases_at_chi_pi_minus_002_q001=np.round(np.sort(ph_x2), 6).tolist(),
            sorted_phases_xyz=np.round(np.sort(ph_xyz2), 6).tolist(),
        )
        say(f"  [A!=B ({A:3d},{B:3d}) f={f:3d}] min_iso_dev={best_sym_iso[0]:.4e} (chi={best_sym_iso[1]:.4f}), unit_err={max_unit_err:.1e}; ph(pi-0.02, qx=0.01)={np.round(np.sort(ph_x2), 5).tolist()}")
    elif A == B and A != 0:
        # Check exact shifted Dirac shell (omega + 30 m)^2 = (30 m)^2 + (|A| |q|)^2 at chi = pi - 0.02 (m = 0.01, M_day = 0.3):
        chi_s = math.pi - 0.02
        m_chi = (math.pi - chi_s) / 2.0
        M_h = 30.0 * m_chi   # half-mass = 0.30 -> rest phases {0, -0.60}
        for dn, dvec in dirs.items():
            ph, _ = ring_eigenphases(g30, lam * dvec, chi_s)
            # Look at the two non-zero moving phases: (at q=0, rest phases are {0, -0.60}; Dirac roots are -M_h +- sqrt(M_h^2 + (|A|*lam)^2)):
            pred_p = -M_h + math.sqrt(M_h**2 + (abs(A) * lam)**2)
            pred_m = -M_h - math.sqrt(M_h**2 + (abs(A) * lam)**2)
            err_p = min(abs(ph - pred_p))
            err_m = min(abs(ph - pred_m))
            if dn == "x":
                aeqb_summary[f"({A},{B})"] = dict(A=A, pred_p=pred_p, pred_m=pred_m, err_p=float(err_p), err_m=float(err_m))
                say(f"  [A=B  ({A:3d},{B:3d}) f={f:3d}] Dirac shell check (M/2={M_h:.2f}): err+={err_p:.2e}, err-={err_m:.2e}")

# 2. Check the 16-wire quaternion (L, R) coin V* with detuned coin C_chi vs mass swap m (B1 + CRY-1050):
say("\n(3) Comparing M(chi) (coin angle on 8 links) vs M(m) (16-wire L/R mass swap):")
# Standard 16-wire swap: cos(m) I + i sin(m) R_swap where R_swap swaps L (8) <-> R (8) via S8 or I8.
# In B1, U_t = blk(exp(i g theta) S8, exp(-i g theta) S8) (or R_S8_conj / R_shift1).
# Evaluate both standalone mass swap (m = 0.01, chi = pi) AND detuned C_chi on top of V* (chi = pi - 0.02, m = 0):
def day_16wire(g30, qvec, chi, m_swap):
    C = negC_chi(chi)
    # Use Rev @ diag(e^{i g th}) @ C on L, and conj / negative on R (or S8_conj swapped as B1!), plus swap exp(i m X):
    # First check standard V* from CRY-1026/1050 (U = exp(i m R) @ blk(Rev D C_chi, Rev D* C_chi*)):
    # Wait in CRY-1050/B1: C_chi is on BOTH 8-blocks, and mass swap is cos(m)I_16 + i sin(m) [[0, I8], [I8, 0]] (or [[0, S8], [S8, 0]])!
    Swap = np.block([[np.zeros((8,8)), I8], [I8, np.zeros((8,8))]]) * (1j * math.sin(m_swap)) + np.eye(16) * math.cos(m_swap)
    th8 = sv8 @ qvec
    D = np.eye(16, dtype=complex)
    for gt in g30:
        UL = Rev @ np.diag(np.exp(1j * gt * th8)) @ C
        UR = Rev @ np.diag(np.exp(-1j * gt * th8)) @ C
        U_step = Swap @ np.block([[UL, np.zeros((8,8))], [np.zeros((8,8)), UR]])
        D = U_step @ D
    return np.angle(np.linalg.eigvals(D))

# Test on ring (A=1, B=1) and ring (A=-6, B=9):
for label, r_pick in [("A=B (1,1)", [r for r in AeqB_rings if r['A']==1][0]),
                      ("A!=B (-6,9)", [r for r in AneqB_rings if r['A']==-6 and r['B']==9][0]),
                      ("A=-B (-15,15)", [r for r in AneqB_rings if r['A']==-15 and r['B']==15][0])]:
    ph_chi = np.sort(day_16wire(r_pick['g30'], 0.01 * dirs['x'], math.pi - 0.02, 0.0))
    ph_m = np.sort(day_16wire(r_pick['g30'], 0.01 * dirs['x'], math.pi, 0.01))
    ph_rest_chi = np.sort(day_16wire(r_pick['g30'], np.zeros(3), math.pi - 0.02, 0.0))
    ph_rest_m = np.sort(day_16wire(r_pick['g30'], np.zeros(3), math.pi, 0.01))
    n_gapped_chi = int(np.sum(np.abs(ph_rest_chi) > 1e-4))
    n_gapped_m = int(np.sum(np.abs(ph_rest_m) > 1e-4))
    say(f"  [{label:16s}] chi=pi-0.02 (m=0): gapped_at_rest={n_gapped_chi}/16; m=0.01 (chi=pi): gapped_at_rest={n_gapped_m}/16, min|ph(q=0)|={np.abs(ph_rest_m).min():.4f}, max_diff={float(np.max(np.abs(ph_chi - ph_m))):.4f}")

# 3. Stroboscopic day at special angles chi = pi +- 2*pi/30 and pi +- 2*pi/60:
say("\n(4) Stroboscopic day at chi = pi +- 2*pi/30 and pi +- 2*pi/60:")
strob_res = {}
for cname, chi_val in special_chis:
    D0 = day_matrix_8(AeqB_rings[0]['g30'], np.zeros(3), chi_val)
    rest_diff_I = float(np.abs(D0 - np.eye(8)).max())
    ev0 = np.sort(np.angle(np.linalg.eigvals(D0)))
    # Check small-q curvature on A=B (A=1) and A!=B (-6, 9):
    ph_ab_005, _ = ring_eigenphases(AeqB_rings[0]['g30'], 0.005 * dirs["x"], chi_val)
    ph_ab_010, _ = ring_eigenphases(AeqB_rings[0]['g30'], 0.010 * dirs["x"], chi_val)
    # Look at moving symmetric modes near 0: slope at 0.01 vs 0.005 (ratio 2 = linear, ratio 4 = quadratic mass shell):
    pos_005 = np.sort(np.abs(ph_ab_005))[-2:]
    pos_010 = np.sort(np.abs(ph_ab_010))[-2:]
    ratios = (pos_010 / np.maximum(pos_005, 1e-15)).tolist()
    strob_res[cname] = dict(chi=chi_val, m_chi=(math.pi - chi_val)/2.0, rest_D_minus_I=rest_diff_I, rest_phases=np.round(ev0, 6).tolist(), small_q_top2_005=pos_005.tolist(), small_q_top2_010=pos_010.tolist(), ratios=ratios)
    say(f"  [{cname:10s}] ||D(0)-I||={rest_diff_I:.2e}, rest_phases={np.round(ev0, 4).tolist()}, top2_ratio(0.01/0.005)={[round(z, 3) for z in ratios]}")

# Verify exact spectral equality Frame A vs Frame B on g8-conjugated rings (oB = [IDX[g8 r] for r in oA]) at chi = pi - 0.02 and pi + 2*pi/30:
max_AB_spec_diff = 0.0
for rA in ringsA:
    oB_roots = [IDX[tuple(int(x) for x in (g8 @ R[i]))] for i in rA['roots']]
    rB_match = [rb for rb in ringsB if set(rb['roots']) == set(oB_roots)][0]
    gvecB = np.array([int(gvB @ r) for r in R])
    g30_B_aligned = [int(gvecB[oB_roots[t % len(oB_roots)]]) for t in range(30)]
    assert g30_B_aligned == rA['g30']
    for chi_t in (math.pi - 0.02, math.pi + 2*math.pi/30.0):
        phA = np.sort(ring_eigenphases(rA['g30'], 0.01 * dirs['xyz'], chi_t)[0])
        phB = np.sort(ring_eigenphases(rB_match['g30'], 0.01 * dirs['xyz'], chi_t)[0])
        max_AB_spec_diff = max(max_AB_spec_diff, float(np.max(np.abs(phA - phB))))
say(f"\n(5) Max spectral difference Frame A (W) vs g8-conjugated Frame B (H0) across ALL 23 rings (including cyclic start shift): {max_AB_spec_diff:.2e}")

RES = dict(
    frameA_eq_frameB_rings=True,
    max_frameA_frameB_spec_diff=max_AB_spec_diff,
    AeqB_dirac_shell=aeqb_summary,
    AneqB_scan=aneqb_summary,
    stroboscopic=strob_res,
)
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(RES, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(lines) + "\n")
say("DONE B9.")
