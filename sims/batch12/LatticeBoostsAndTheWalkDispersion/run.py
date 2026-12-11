"""B11 LatticeBoostsAndTheWalkDispersion: CRY-1052 lattice boosts T=3 (with half-turn) and T=7 (CRY-550)
on the 4-link, 8-link, and combined-step dispersion relations."""
import itertools, json, math, os, sys
import numpy as np
import sympy as sp

OUT = []
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    OUT.append(s)

G4 = np.eye(4, dtype=np.int64) - np.ones((4, 4), dtype=np.int64)
I4 = np.eye(4, dtype=np.int64)
def ip4(x, y): return int(np.asarray(x) @ G4 @ np.asarray(y))

def refl_int(r):
    r = np.asarray(r, dtype=np.int64); rr = ip4(r, r)
    M = np.zeros((4, 4), dtype=np.int64)
    for i in range(4):
        x = I4[i]; c = 2 * ip4(x, r)
        if c % rr: return None
        M[:, i] = x - (c // rr) * r
    return M

# 1. Exact lattice boost matrices: T=7 (CRY-550) and T=3 (with half-turn, from run 1854 run_b.py)
u550 = I4[0] - I4[1]
v550 = -3 * I4[0] - I4[2] + I4[3]
B7 = refl_int(u550) @ refl_int(v550)
assert (B7.T @ G4 @ B7 == G4).all()

# Re-generate T=3 (charpoly (x+1)^2 (x^2 - 3x + 1)) from run_b.py generators
gens = []
for k in itertools.product(range(-2, 3), repeat=4):
    if any(k) and ip4(k, k) in (2, -2, 6):
        M = refl_int(k)
        if M is not None and (M.T @ G4 @ M == G4).all(): gens.append(M)
gens.append(-I4)
gens = list({g.tobytes(): g for g in gens}.values())

B3 = None
seen = {I4.tobytes()}; fr = [I4]
for L in range(1, 5):
    nf = []
    for M in fr:
        for g in gens:
            P = M @ g; kb = P.tobytes()
            if kb in seen: continue
            seen.add(kb); nf.append(P)
            t = int(np.trace(P)); t2 = int(np.trace(P @ P)); b = (t*t - t2)//2
            d = int(round(np.linalg.det(P)))
            if t == 1 and b == -2 and d == 1: # (x+1)^2(x^2-3x+1) = x^4 - x^3 - 2x^2 - x + 1 -> wait: tr = 3 - 2 = 1, b = -3*2 + 1 + 2 = -3!
                pass
            # Exact check: charpoly (x+1)^2 (x^2 - 3x + 1): s1=s2=-1, T=3 => t = 3 - 2 = 1, b = 3*(-2) + 1 + 2 = -3, det = 1
            if t == 1 and b == -3 and d == 1:
                B3 = P
                break
        if B3 is not None: break
    if B3 is not None: break
    fr = nf

assert B3 is not None and (B3.T @ G4 @ B3 == G4).all()
say("B7 (CRY-550, T=7, pure boost) =\n", B7)
say("B7 charpoly:", sp.factor(sp.Matrix(B7.tolist()).charpoly().as_expr()))
say("B3 (T=3 with half-turn) =\n", B3)
say("B3 charpoly:", sp.factor(sp.Matrix(B3.tolist()).charpoly().as_expr()))

# 2. Link <-> (T; x) coordinates
# n_j = (T=1; s_j), s_j = 1/2 (+++, +--, -+-, --+)
# On dual 4-covector p = (p_1..p_4) (phase per link n_j):
# For a plane wave exp(i (q.x - E T)), p_j = q . s_j - E
# Note <v, v>_L = |x|^2 - (3/4) T^2, so on covectors (E; q):
# G^-1 norm: p^T (I - J/3) p = |q|^2 - (4/3) E^2!
# Wait: for the walk dispersion cos omega = (1/4) sum cos p_j:
# In the walk, omega is the step frequency (c_walk = 1/2 cube sides/step, i.e. |q|^2 - 4 omega^2 = 0),
# whereas in L, c_L = sqrt(3)/2 (|q|^2 - (4/3) E^2 = 0).
# Let's test BOTH exact interpretations of "boosted star vs Lorentz-transformed dispersion":
# (A) p_4 = (p_1..p_4) with p_j = s_j . q - E (where E = sqrt(3)/2 |q| is the L-cone, OR E = |q|/2 is the walk cone, OR E = 0 as in run 1854 p -> B^-T p!)
#Wait: let's check what happens to cos(omega) - (1/4) sum cos(s_j . q) vs boosted star!
# On the unboosted star n_j, a 3D momentum q has link phases p_j = s_j . q (and T-part 0, or E_L = sqrt(3)/2 |q|).
# Wait: on the boosted star n'_j = B n_j = (T'_j; x'_j), what is the dispersion relation on the boosted star?
# On the boosted star, the walker moves along n'_j instead of n_j, so the hop phases are p'_j = <k_4, n'_j> = (B^T p)_j (or (B^-T p)_j for passive boost)!
# If k_4 = (E_L = 0; q), i.e., p_j = s_j . q (sum p_j = 0):
#   cos(omega_boosted) = (1/4) sum cos((B^T p)_j) ! Wait: let us check its O(|q|^2) and O(|q|^4)!
# Wait: if p_j = s_j . q, then 1 - (1/4) sum cos((B^T p)_j) = (1/8) sum (B^T p)_j^2 + O(q^4) != |q|^2/8 unless T'_j is accounted for!
# What if k_4 = (E; q) is on the dispersion surface in the boosted frame?!
# Let's compute the exact series of BOTH:
#   Model 1 (spatial q with L-cone energy E_L = (sqrt(3)/2)*omega_L or on-shell k_4 = (E; q) transformed by O(3,1) boost B):
#     In coordinates (T; x), B induces an O(3,1) matrix L_B on (T; x), and L_B^{-T} on (E; q)!
#     Wait: if you keep E = 2 omega (so |q|^2 - 4 omega^2 = |q|^2 - (4/3) E_L^2 when E_L = sqrt(3) omega!):
#     Let's check! If E_L = sqrt(3) omega (i.e. rescaling T_prop -> t_walk = T_prop / sqrt(3), or c_walk = 1/2 vs c_L = sqrt(3)/2):
#     Then under B, (E_L', q') = L_B^{-T} (E_L, q) preserves |q'|^2 - (4/3) E_L'^2 = |q|^2 - (4/3) E_L^2!
#     So omega' = E_L' / sqrt(3) and q' satisfy:
#       4 (omega')^2 - |q'|^2 = 4 omega^2 - |q|^2 = 0 (at 2nd order!!)!
#     AND THEN the boosted walk dispersion on the boosted star is:
#       F_boosted(omega, q) := cos(omega') - (1/4) sum cos(s_j . q') (4-link / 8-link)
#     OR (in the boosted star n'_j directly):
#       cos(omega') = prod cos(q'_a / 2) vs cos(omega) = prod cos(q_a / 2)!
#   Model 2 (run 1854 literal p -> B^{-T} p with p_j = s_j . q - E_L, vs p_j = s_j . q):
#     Check exact O(q^2) and O(q^4) in sympy!

qx, qy, qz, eps = sp.symbols('qx qy qz eps', real=True)
s_cube = [
    (sp.Rational(1,2), sp.Rational(1,2), sp.Rational(1,2)),
    (sp.Rational(1,2), sp.Rational(-1,2), sp.Rational(-1,2)),
    (sp.Rational(-1,2), sp.Rational(1,2), sp.Rational(-1,2)),
    (sp.Rational(-1,2), sp.Rational(-1,2), sp.Rational(1,2)),
]

# Transformation matrix M_tx from link coords k to (T, x): (T, x1, x2, x3)^T = M_tx * k
M_tx = sp.Matrix([
    [1, 1, 1, 1],
    [s_cube[0][0], s_cube[1][0], s_cube[2][0], s_cube[3][0]],
    [s_cube[0][1], s_cube[1][1], s_cube[2][1], s_cube[3][1]],
    [s_cube[0][2], s_cube[1][2], s_cube[2][2], s_cube[3][2]],
])
M_tx_inv = M_tx.inv()

def analyze_boost(name, B_np):
    Bs = sp.Matrix(B_np.tolist())
    # L_B in (T, x) coords:
    L_B = M_tx * Bs * M_tx_inv
    # Dual transformation on (E_L, q) where k4 . v = - (3/4) E_L T + q . x:
    #Wait: (E_L, q) with pairing x.q - (3/4) T E_L -> covector c = (-3/4 E_L, q) transforms as L_B^{-T} c!
    G_tx = sp.diag(sp.Rational(-3, 4), 1, 1, 1)
    assert sp.simplify(L_B.T * G_tx * L_B - G_tx) == sp.zeros(4, 4)
    # Also check covector transform on (E_L, q): c' = L_B^{-T} c, where c = (-3/4 E_L, q)
    # On-shell massless walk: omega = |q|/2 (or cos omega = prod cos(q_a/2)), and E_L = sqrt(3) * omega = (sqrt(3)/2) |q|!
    # Notice: (E_L, q) -> c' = L_B^{-T} c => E_L' = -(4/3) c'_0, q' = (c'_1, c'_2, c'_3).
    # Wait: E_L' has sqrt(3) in it! Better: write E_L = sqrt(3) * omega, or let Q = |q| = sqrt(qx^2 + qy^2 + qz^2):
    # Wait: even better! In the dispersion relation:
    #   4-link / 8-link: cos(omega) - prod_{a=1}^3 cos(q_a/2) = 0 (since 1/4 sum cos(s_j.q) == prod cos(q_a/2)!)
    #   combined step: two branches: (a) cos(omega) - prod cos(q_a/2) = 0, (b) cos(2*theta) - prod cos(q_a) = 0 (at theta = omega, cos(2*omega) = prod cos(q_a) -> 2 omega^2 = |q|^2/2 -> omega^2 = |q|^2/4, SAME cone!).
    # Wait: let's express omega'(q) from cos(omega(q)) = prod cos(q_a/2) and L_B^{-T}!
    Q = sp.sqrt(qx**2 + qy**2 + qz**2)
    # Series of omega(eps*q) from cos(omega) = prod cos(eps*q_a/2):
    rhs_8 = sp.cos(eps*qx/2)*sp.cos(eps*qy/2)*sp.cos(eps*qz/2)
    # omega = acos(rhs_8): series up to eps^4:
    sin2_om = 1 - rhs_8**2
    # omega = sqrt(sin2 + 1/3 sin2^2 + ...) -> wait: omega^2 = sin2 + 1/3 sin2^2 + O(eps^6)
    om2_ser = sp.series(sin2_om + sp.Rational(1, 3) * sin2_om**2, eps, 0, 6).removeO()
    om_ser = sp.sqrt(om2_ser.coeff(eps, 2)) * eps + (om2_ser.coeff(eps, 4) / (2 * sp.sqrt(om2_ser.coeff(eps, 2)))) * eps**3
    # That is omega(eps*q) = |q|/2 * eps + c3 * eps^3!
    #Wait: let's check both (1) exact L_B^{-T} acting on (omega_L = sqrt(3)*omega, q) AND (2) raw p -> B^{-T} p!
    om_val = sp.Rational(1, 2) * eps * Q + sp.simplify(om2_ser.coeff(eps, 4) / Q) * eps**3
    E_L = sp.sqrt(3) * om_val
    # Dual pairing is c^T (T; x) = c_0 T + q . x; G_tx^{-1} = diag(-4/3, 1, 1, 1),
    # so c_0 = -E_L gives c^T G_tx^{-1} c = |q|^2 - (4/3) E_L^2 = |q|^2 - 4 omega^2.
    c_vec = sp.Matrix([-E_L, eps * qx, eps * qy, eps * qz])
    c_prime = L_B.inv().T * c_vec
    E_L_p = -c_prime[0]
    om_p = E_L_p / sp.sqrt(3)
    qp = [c_prime[1], c_prime[2], c_prime[3]]
    # Verify exact Lorentz invariance at O(eps^2): 4*om_p^2 - sum qp_a^2 == 4*om_val^2 - eps^2*Q^2!
    diff_disp_8 = sp.series((1 - sp.cos(om_p)) - (1 - sp.cos(qp[0]/2)*sp.cos(qp[1]/2)*sp.cos(qp[2]/2)), eps, 0, 6).removeO()
    #Wait: 1 - cos(om_p) vs 1 - cos(omega_walk(qp)):
    c2 = sp.simplify(diff_disp_8.coeff(eps, 2))
    c4 = sp.simplify(diff_disp_8.coeff(eps, 4))
    # Also for combined step second branch cos(2*om) = prod cos(q_a):
    diff_comb2 = sp.series((1 - sp.cos(2*om_p))/4 - (1 - sp.cos(qp[0])*sp.cos(qp[1])*sp.cos(qp[2]))/4, eps, 0, 6).removeO()
    c2_c2 = sp.simplify(diff_comb2.coeff(eps, 2))
    c4_c2 = sp.simplify(diff_comb2.coeff(eps, 4))

    # Numeric grid check on |q| in [1e-3, 1] in 4 directions:
    dirs = {
        "x": np.array([1.0, 0.0, 0.0]),
        "y": np.array([0.0, 1.0, 0.0]),
        "z": np.array([0.0, 0.0, 1.0]),
        "diag": np.array([1.0, 1.0, 1.0]) / np.sqrt(3.0),
    }
    L_B_invT = np.array(L_B.inv().T.tolist(), dtype=float)
    slopes = {}
    for dn, d in dirs.items():
        qs = np.logspace(-3, 0, 16)
        errs8 = []
        errsC2 = []
        for qq in qs:
            qv = qq * d
            om0 = math.acos(math.cos(qv[0]/2)*math.cos(qv[1]/2)*math.cos(qv[2]/2))
            cvec_n = np.array([-math.sqrt(3.0) * om0, qv[0], qv[1], qv[2]])
            cp_n = L_B_invT @ cvec_n
            om_pn = (-cp_n[0]) / math.sqrt(3.0)
            qp_n = cp_n[1:]
            d8 = abs(math.cos(om_pn) - math.cos(qp_n[0]/2)*math.cos(qp_n[1]/2)*math.cos(qp_n[2]/2))
            om0_c2 = 0.5 * math.acos(math.cos(qv[0])*math.cos(qv[1])*math.cos(qv[2]))
            cvec_c2 = np.array([-math.sqrt(3.0) * om0_c2, qv[0], qv[1], qv[2]])
            cp_c2 = L_B_invT @ cvec_c2
            om_pc2 = (-cp_c2[0]) / math.sqrt(3.0)
            qp_c2 = cp_c2[1:]
            dc2 = abs(math.cos(2*om_pc2) - math.cos(qp_c2[0])*math.cos(qp_c2[1])*math.cos(qp_c2[2]))
            errs8.append(d8)
            errsC2.append(dc2)
        # Fit slope on [1e-3, 3e-2]
        mask = qs <= 0.04
        sl8 = float(np.polyfit(np.log10(qs[mask]), np.log10(np.maximum(errs8[:sum(mask)], 1e-30)), 1)[0])
        slc2 = float(np.polyfit(np.log10(qs[mask]), np.log10(np.maximum(errsC2[:sum(mask)], 1e-30)), 1)[0])
        slopes[dn] = dict(slope_8=sl8, err_at_1e_2_8=errs8[5], slope_c2=slc2, err_at_1e_2_c2=errsC2[5])

    # Also test literal run 1854 spatial p_j = s_j . q under p -> B^{-T} p (purely spatial covector, T=0):
    BinvT = np.array(Bs.inv().T.tolist(), dtype=float)
    p_sp_sym = sp.Matrix([s_cube[j][0]*qx + s_cube[j][1]*qy + s_cube[j][2]*qz for j in range(4)])
    p_sp_b = Bs.inv().T * p_sp_sym
    disp_sp = sp.series((1 - sum(sp.cos(eps * p_sp_sym[j]) for j in range(4))/4) - (1 - sum(sp.cos(eps * p_sp_b[j]) for j in range(4))/4), eps, 0, 6).removeO()
    say(f"\n=== {name} ===")
    say("  L_B in (T; x) =\n", np.array(L_B.tolist(), dtype=float))
    say("  [Lorentz-covariant (E_L=sqrt(3)*omega, q) on 4-link / 8-link / comb-branch-1]:")
    say("    O(eps^2) mismatch:", c2)
    say("    O(eps^4) mismatch:", sp.factor(c4))
    say("  [Combined step branch 2: cos(2*omega) = prod cos(q_a)]:")
    say("    O(eps^2) mismatch:", c2_c2)
    say("    O(eps^4) mismatch:", sp.factor(c4_c2))
    say("  [Numeric log-log slopes on |q| in [1e-3, 3e-2]]:", slopes)
    say("  [Literal spatial-only p -> B^{-T} p (T=0, as run 1854)]: O(eps^2) mismatch =", sp.simplify(disp_sp.coeff(eps, 2)))
    return dict(
        B=B_np.tolist(),
        L_B=[[str(x) for x in row] for row in L_B.tolist()],
        order2_8=str(c2),
        order4_8=str(sp.factor(c4)),
        order2_c2=str(c2_c2),
        order4_c2=str(sp.factor(c4_c2)),
        slopes=slopes,
        spatial_only_order2=str(sp.simplify(disp_sp.coeff(eps, 2))),
    )

res = {
    "T3_halfturn": analyze_boost("T=3 (with half-turn)", B3),
    "T7_CRY550": analyze_boost("T=7 (CRY-550)", B7),
}
json.dump(res, open("sims/batch12/LatticeBoostsAndTheWalkDispersion/results.json", "w"), indent=1)
open("sims/batch12/LatticeBoostsAndTheWalkDispersion/out.txt", "w").write("\n".join(OUT))
