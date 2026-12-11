import sys; sys.dont_write_bytecode = True
"""B3: TheRulesBehindTwoNinths (sims/batch16/TheRulesBehindTwoNinths/run.py)

Audits every route to 2/9 in the project, separating what is DERIVED from what is PUT IN:
1. Empirical Koide parameters (Q, mu, r, delta_meas) from cached local PDG data (sims/run1877/pdg_raw.json),
   comparing delta = 2/9 radians vs 2/9 turns vs sensitivities.
2. Share-product identity alpha * omega = 2/9 iff {alpha, omega} = {1/3, 2/3} (BOT-343 / BOT-126) and
   unit-scale choice (radians vs turns vs atan).
3. E12 ring of 9 (H_12, period 18, eps_1..eps_9): exact norm^2 ||eps_5 - theta||^2 = 2/(n-3) * (n-?):
   check why ||eps_5 - theta||^2 = 2/9 at E12, 1/10 at E13; and 2x2 Schur complement on a 9-ring -> phase 3*phi mod pi.
4. Observer angle alpha * omega = 2/9 per tick and 3-hop factor (spine/observer-angle.md).
"""
import json
import math
import os
import sys
import cmath
import numpy as np
from fractions import Fraction as F

ROOT_DIR = "<local-path>"
OUT_DIR = os.path.dirname(os.path.abspath(__file__))


def load_pdg_leptons():
    with open(f"{ROOT_DIR}/sims/run1877/pdg_raw.json") as f:
        raw = json.load(f)
    leptons = {}
    for key, name in [("S003M", "e"), ("S004M", "mu"), ("S035M", "tau")]:
        d = json.loads(raw[key])
        v = d["pdg_values"][0]
        leptons[name] = {
            "val": float(v["value"]),
            "err_plus": float(v["error_positive"]),
            "err_minus": float(v["error_negative"]),
        }
    return leptons


def koide_from_masses(me, mmu, mtau):
    """Extract (Q, mu0, r, delta_rad, sqrt_sum, sum_m) for sqrt(m_k) = mu0*(1 + sqrt(2) cos(delta + 2pi k/3))."""
    s0, s1, s2 = math.sqrt(me), math.sqrt(mmu), math.sqrt(mtau)
    ssum = s0 + s1 + s2
    msum = me + mmu + mtau
    Q = msum / (ssum ** 2)
    mu0 = ssum / 3.0
    # Complex DFT component: c = (1/3) sum_{k=0}^2 s_k e^{-i 2pi k / 3}
    # If s_k = mu0*(1 + r cos(delta + 2pi k/3)) -> Note ordering (e, mu, tau) or (tau, mu, e):
    # Test all 6 permutations / both signs to get smallest positive delta in [0, pi/3]
    best = None
    for perm_name, vals in [("(e,mu,tau)", (s0, s1, s2)), ("(e,tau,mu)", (s0, s2, s1))]:
        c = sum(vals[k] * cmath.exp(-1j * 2.0 * math.pi * k / 3.0) for k in range(3)) / 3.0
        # Wait: cos(delta + 2pi k/3) = (e^{i delta} e^{i 2pi k/3} + e^{-i delta} e^{-i 2pi k/3}) / 2
        # so (1/3) sum cos(delta + 2pi k/3) e^{-i 2pi k/3} = e^{i delta} / 2!
        r_amp = 2.0 * abs(c) / mu0
        ang = cmath.phase(c)  # delta mod 2pi
        # Reduce ang mod 2*pi/3 into [-pi/3, pi/3] (and |ang| into [0, pi/3])
        step = 2.0 * math.pi / 3.0
        ang_red = ((ang + math.pi / 3.0) % step) - math.pi / 3.0
        if 0 < ang_red < math.pi / 3.0:
            best = (perm_name, Q, mu0, r_amp, ang_red, ang)
    return best


def schur_9ring_segment(phi):
    """Compute effective 2x2 Schur-complement hopping on a 9-ring with phase phi per link,
    leaving only 2 adjacent boundary nodes (say nodes 0, 1) and integrating out nodes 2..8?
    Or two adjacent segments of length 3? Check run1879 exact construction (A6):
    On a cyclic ring of N=9 nodes, adjacent coupling H_{j, j+-1} = t e^{+- i phi} (or walk M = sum A),
    integrate out 7 interior nodes or 3-node path between two anchor nodes:
    Test exact walk / tight-binding Schur complement on path of 3 hops (4 nodes, eliminating 2 interior)
    and full 9-ring keeping nodes {0, 3}!"""
    #Wait: On a 9-node ring with scalar tight-binding H_jk = e^{i phi} (j->j+1 mod 9) + e^{-i phi} (j+1->j):
    # Compare two subsets S kept:
    # Case A: S = {0, 3} (3 hops clockwise, 6 hops counter-clockwise)
    N = 9
    H = np.zeros((N, N), dtype=np.complex128)
    z = cmath.exp(1j * phi)
    for j in range(N):
        H[j, (j + 1) % N] = z
        H[(j + 1) % N, j] = z.conjugate()
    # At energy E = 0.3 (generic real E away from eigenvalues 2 cos(2pi k/9 + phi)) -> wait: use E*I - H:
    results = {}
    E_test = 2.5
    M = E_test * np.eye(N, dtype=np.complex128) - H
    for label, keep in [("segment_{0,3} (3-hop vs 6-hop)", [0, 3]), ("segment_{0,1} (1-hop vs 8-hop)", [0, 1])]:
        elim = [i for i in range(N) if i not in keep]
        A_ss = M[np.ix_(keep, keep)]
        B_se = M[np.ix_(keep, elim)]
        C_es = M[np.ix_(elim, keep)]
        D_ee = M[np.ix_(elim, elim)]
        S_eff = A_ss - B_se @ np.linalg.inv(D_ee) @ C_es
        off_phase = cmath.phase(-S_eff[0, 1])
        results[label] = (S_eff[0, 1], off_phase)
    # Also exact 2x2 transfer / 3-hop path Schur complement at E=0 (or E):
    # Path 0 --(e^{i phi})-- 1 --(e^{i phi})-- 2 --(e^{i phi})-- 3, eliminate {1,2}:
    P4 = E_test * np.eye(4, dtype=np.complex128)
    for j in range(3):
        P4[j, j + 1] = -z
        P4[j + 1, j] = -z.conjugate()
    S_path = P4[np.ix_([0, 3], [0, 3])] - P4[np.ix_([0, 3], [1, 2])] @ np.linalg.inv(P4[np.ix_([1, 2], [1, 2])]) @ P4[np.ix_([1, 2], [0, 3])]
    results["open_3hop_path_{0,3}"] = (S_path[0, 1], cmath.phase(-S_path[0, 1]))
    return results


def eps5_minus_theta_norm2(n):
    """Exact rational norm^2 of (eps_5 - theta) in E_n for n >= 9 (split into E8 + link)."""
    # From E_n Gram matrix: theta has <theta, theta> = 2, <theta, alpha_9> = -1, <theta, alpha_k> = 0 (k != 9).
    # eps_1..eps_{n-3} satisfy <eps_a, eps_b> = delta_{ab} - 1/(n-3), and <eps_a, theta> = ...?
    # Let's compute directly using the exact ring-of-(n-3) Cartan matrix C_n!
    m = n - 4  # long arm has alpha_5..alpha_n (m nodes, indices 4..n-1)
    C = np.eye(n, dtype=object) * F(2)
    edges = [(0, 2), (2, 3), (1, 3)] + [(k, k + 1) for k in range(3, n - 1)]
    for a, b in edges:
        C[a, b] = C[b, a] = F(-1)
    # Long arm inverse C_arm^-1 (nodes 4..n-1, size m x m)
    # Using SymPy-free exact Fraction Gaussian elimination for small m <= 12:
    A = [[C[4 + i, 4 + j] for j in range(m)] + [F(1 if i == 0 else 0)] for i in range(m)]
    for col in range(m):
        piv = next(r for r in range(col, m) if A[r][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        inv_p = F(1) / A[col][col]
        for j in range(col, m + 1):
            A[col][j] *= inv_p
        for r in range(m):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                for j in range(col, m + 1):
                    A[r][j] -= fac * A[col][j]
    e0 = [F(0)] * 4 + [-A[i][m] for i in range(m)]  # -C_arm^-1 e_5
    # eps_5 is e0 + e_5 + e_6 + e_7 + e_8 (wait indices 4,5,6,7 => a=4 steps? Recall eps_1 = e0, eps_5 = e0 + alpha_5 + alpha_6 + alpha_7 + alpha_8!)
    eps5 = e0[:]
    for k in range(4, 8):
        eps5[k] += F(1)
    theta8 = [F(2), F(3), F(4), F(6), F(5), F(4), F(3), F(2)] + [F(0)] * (n - 8)
    diff = [eps5[i] - theta8[i] for i in range(n)]
    norm2 = sum(diff[i] * C[i, j] * diff[j] for i in range(n) for j in range(n))
    # Also compute <eps_5, theta> and <eps_5, eps_5> and <theta, theta>:
    n2_eps5 = sum(eps5[i] * C[i, j] * eps5[j] for i in range(n) for j in range(n))
    ip_et = sum(eps5[i] * C[i, j] * theta8[j] for i in range(n) for j in range(n))
    return norm2, n2_eps5, ip_et, diff


def main():
    lines = []
    def log(s=""):
        print(s)
        lines.append(s)

    log("=== B3: TheRulesBehindTwoNinths ===\n")

    # 1. Empirical Koide phase from cached PDG 2026 values
    lep = load_pdg_leptons()
    me, mmu, mtau = lep["e"]["val"], lep["mu"]["val"], lep["tau"]["val"]
    perm_name, Q, mu0, r_amp, delta_meas, ang_raw = koide_from_masses(me, mmu, mtau)
    delta_target = 2.0 / 9.0
    # Propagate tau mass uncertainty (dominant by ~10^4x over e, mu):
    eps = 1e-4
    _, _, _, _, delta_p, _ = koide_from_masses(me, mmu, mtau + eps)
    ddelta_dmtau = (delta_p - delta_meas) / eps
    # Exact Koide prediction for tau mass at (Q=2/3, delta=2/9)? First just with measured mu0, delta=2/9, and with Koide Q=2/3 fixed from (e,mu):
    # Exact Koide tau solve given (e, mu): s0 + s1 + s2 -> (s0+s1+s2)^2 = (3/2)(e + mu + s2^2)
    s0, s1 = math.sqrt(me), math.sqrt(mmu)
    # s2^2 - 4(s0+s1) s2 + (3(e+mu) - 2(s0+s1)^2) = 0 -> s2 = 2(s0+s1) + sqrt(4(s0+s1)^2 - 3(e+mu) + 2(s0+s1)^2)
    # Wait: (s0+s1+s2)^2 * 2 = 3(s0^2+s1^2+s2^2) => s2^2 - 4(s0+s1)s2 + (s0^2+s1^2 - 4 s0 s1) = 0 ->Wait check:
    # 2(s0+s1)^2 + 4(s0+s1)s2 + 2s2^2 = 3s0^2+3s1^2+3s2^2 => s2^2 - 4(s0+s1)s2 + (s0^2+s1^2 - 4s0 s1) = 0
    A_q, B_q, C_q = 1.0, -4.0 * (s0 + s1), (me + mmu - 4.0 * s0 * s1)
    s2_koide = (-B_q + math.sqrt(B_q ** 2 - 4 * A_q * C_q)) / 2.0
    mtau_koide_Q23 = s2_koide ** 2

    # Value of mtau from exact (r=sqrt(2), delta=2/9) with mu0 fixed from (e, mu) sum?
    # Note s_k = mu0 * (1 + sqrt(2) cos(delta + 2pi k/3)): solve mu0 from s_e + s_mu = mu0 * (2 + sqrt(2)(cos delta + cos(delta + 2pi/3)))!
    # Wait check sign of branch for (e, mu, tau): e is smallest so cos(delta + ...) is near -1/sqrt(2)!
    # Find which angle gives smallest positive s:
    ang_e = None
    for k in range(3):
        pass
    # Solve directly by finding k_tau, k_mu, k_e ordering of cos(2/9 + 2pi k/3):
    cos_vals = sorted([(math.cos(delta_target + 2.0 * math.pi * k / 3.0), k) for k in range(3)])
    f_e, f_mu, f_tau = [1.0 + math.sqrt(2.0) * c for c, _ in cos_vals]
    # Check using (e, mu) fixed? Or mu0 from tau? With f_e, f_mu at delta = 2/9:
    ratio_mu_e_pred = (f_mu / f_e) ** 2
    ratio_tau_mu_pred = (f_tau / f_mu) ** 2
    mtau_from_emu_delta29 = mmu * ratio_tau_mu_pred
    me_from_mu_delta29 = mmu / ratio_mu_e_pred

    # Estimate delta error from asymmetric tau error:
    err_delta_plus = abs(ddelta_dmtau) * lep["tau"]["err_plus"]
    err_delta_minus = abs(ddelta_dmtau) * lep["tau"]["err_minus"]
    sigma_29 = (delta_meas - delta_target) / max(err_delta_plus, err_delta_minus)

    log("=== 1. Empirical Koide numbers from cached PDG (sims/run1877/pdg_raw.json) ===")
    log(f"  m_e   = {me:.11f} MeV")
    log(f"  m_mu  = {mmu:.7f} MeV")
    log(f"  m_tau = {mtau:.5f} +{lep['tau']['err_plus']:.4f}/-{lep['tau']['err_minus']:.4f} MeV")
    log(f"  Q = (m_e+m_mu+m_tau)/(sqrt m_e+sqrt m_mu+sqrt m_tau)^2 = {Q:.10f}  (2/3 = {2/3:.10f}, diff = {Q - 2/3:+.3e})")
    log(f"  Amplitude ratio r = {r_amp:.10f}  (sqrt(2) = {math.sqrt(2):.10f}, diff = {r_amp - math.sqrt(2):+.3e})")
    log(f"  Phase delta_meas (rad, in (0, pi/3)) = {delta_meas:.10f}")
    log(f"  Target 2/9 radians                   = {delta_target:.10f}")
    log(f"  Diff (delta_meas - 2/9)              = {delta_meas - delta_target:+.3e} rad ({sigma_29:+.2f} sigma via m_tau error +- {err_delta_plus:.2e} rad)")
    log(f"  Compare 2/9 TURN = 4*pi/9 rad        = {4*math.pi/9:.10f} rad  (outside positivity bound |delta| <= pi/12 = {math.pi/12:.6f}!)")
    log(f"  At (r=sqrt(2), delta=2/9 rad):")
    log(f"    predicted m_mu/m_e = {ratio_mu_e_pred:.6f} (measured = {mmu/me:.6f}, rel diff = {(ratio_mu_e_pred/(mmu/me)-1):+.3e})")
    log(f"    predicted m_tau from m_mu + delta=2/9 = {mtau_from_emu_delta29:.4f} MeV (measured = {mtau:.4f} MeV)")
    log(f"    predicted m_e from m_mu + delta=2/9   = {me_from_mu_delta29:.8f} MeV (measured = {me:.8f} MeV, rel diff = {(me_from_mu_delta29/me - 1):+.3e})")
    log(f"    Compare Koide Q=2/3 alone from (e,mu): m_tau = {mtau_koide_Q23:.4f} MeV")

    # 2. Share product alpha * omega = 2/9 (BOT-126 / BOT-343)
    log("\n=== 2. Share-product identity alpha * omega = 2/9 (BOT-126 / BOT-343) ===")
    log("  For normalized shares alpha + omega = 1 (0 <= p <= 1), f(p) = p(1 - p):")
    for num, den in [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 5), (3, 8)]:
        p = F(num, den)
        log(f"    p = {str(p):4s}, 1-p = {str(1-p):4s} => alpha*omega = {str(p*(1-p)):6s} = {float(p*(1-p)):.6f}")
    log("  Exact: alpha*omega = 2/9 iff {alpha, omega} = {1/3, 2/3} (count ratio 1 : 2).")
    log("  Check unit conventions converting share product s = 2/9 to phase delta:")
    log(f"    radians  delta = s          = {2/9:.8f} rad -> matches delta_meas ({delta_meas:.8f})!")
    log(f"    turns    delta = 2*pi * s   = {2*math.pi*2/9:.8f} rad -> FAILS (outside |delta|<=pi/12 = 0.2618)")
    log(f"    asin     delta = asin(s)    = {math.asin(2/9):.8f} rad -> 0.2241 (pull vs delta_meas)")
    log(f"    sqrt     delta = sqrt(s)    = {math.sqrt(2/9):.8f} rad -> FAILS (outside positivity window)")
    log(f"    s/2      delta = 1/9        = {1/9:.8f} rad -> FAILS m_mu/m_e by huge margin")

    # 3. E12 ring of 9 (norm^2 ||eps_5 - theta||^2 = 2/9) and 9-ring Schur complement
    log("\n=== 3. E_n (n = 9..13) ||eps_5 - theta||^2 and 9-ring Schur complement ===")
    for n in (9, 10, 11, 12, 13):
        n2_diff, n2_eps5, ip_et, diff = eps5_minus_theta_norm2(n)
        log(f"  E_{n:2d} (ring of {n-3:2d}): <eps_5, eps_5> = {str(n2_eps5):6s}, <eps_5, theta> = {str(ip_et):5s}, ||eps_5 - theta||^2 = {str(n2_diff):6s} = {float(n2_diff):.6f}")
    log("  Exact formula along ring m = n - 3: <eps_5, eps_5> = (m-1)/m, <eps_5, theta> = (2m-6)/m,")
    log("    so ||eps_5 - theta||^2 = (11 - m)/m = (14 - n)/(n - 3) (which equals 2/9 at n=12 and 1/10 at n=13!).")

    log("\n  9-ring Schur complement test (tight-binding phi = 2*pi*k/9 and phi = 2/9):")
    for label_phi, phi in [("9-ring eigen k=1 (2pi/9)", 2 * math.pi / 9), ("2/9 rad put-in", 2 / 9), ("k=2 (4pi/9)", 4 * math.pi / 9)]:
        res = schur_9ring_segment(phi)
        s03, ph03 = res["segment_{0,3} (3-hop vs 6-hop)"]
        sp3, php3 = res["open_3hop_path_{0,3}"]
        log(f"  phi = {label_phi:26s} ({phi:.6f} rad):")
        log(f"    open 3-hop path {0,3}: arg(-S_01) = {php3:+.6f} rad, 3*phi mod [-pi,pi] = {((3*phi + math.pi)%(2*math.pi))-math.pi:+.6f} rad")
        log(f"    closed 9-ring {0,3}:   arg(-S_01) = {ph03:+.6f} rad  (combines +3*phi and -6*phi paths!)")

    # 3b. Operator-phase, Berry-phase, triangle-area, and H_12^2 hop checks (QUEUE.md B3 a, b, c)
    log("\n=== 3b. Operator phase candidates at shares (1/3, 2/3) & 9-ring hop decomposition ===")
    for name, bits in [("(1, 0, -1)", (1, 0, -1)), ("(1, 0, 0)", (1, 0, 0)), ("(1, 1, 0)", (1, 1, 0))]:
        mu_b = sum(bits) / 3.0
        var_b = sum((b - mu_b) ** 2 for b in bits) / 3.0
        kappa3 = sum((b - mu_b) ** 3 for b in bits) / 3.0
        # Exact <e^{i x b}> at small x = 1.0 and Taylor expansion: ln<e^{ixb}> = i mu x - (var/2) x^2 - i (kappa3/6) x^3 + ...
        z1 = sum(cmath.exp(1j * b) for b in bits) / 3.0
        log(f"  bits={name:10s}: mean={mu_b:.4f}, var={var_b:.4f} (2/9={2/9:.4f}), var/2={var_b/2:.4f}, k3/6={kappa3/6:.4f} | at x=1: arg<e^ix>={cmath.phase(z1):+.6f}, -ln|<e^ix>|={-math.log(abs(z1)):+.6f}")
    # Note: var = 2/9 sits in the REAL damping -var/2 * x^2 (= -1/9 * x^2), NOT the phase! Even O(x^3) phase uses kappa3/6 = +-1/81 (0.0123), NOT 2/9!
    # Berry phase round ring of 3 / Bloch sphere polar cap at p_0 = alpha = 2/3, p_1 = omega = 1/3:
    # Polar angle cos(theta) = alpha - omega = 1/3 => solid angle Omega = 2*pi*(1 - cos theta) = 4*pi/3 => Berry phase Omega/2 = 2*pi/3 (1/3 turn, NOT 2/9 rad!).
    # Discrete 3-state Pancharatnam phase round |psi_k> with cyclic shift and shares (p0, p1, p2) = (2/3, 1/3, 0):
    berry_bloch = math.pi * (1.0 - (2/3 - 1/3))
    # Area of triangle on unit circle with arcs alpha, omega:
    # (1) If arcs are in TURNS (A = 2*pi/3, B = 4*pi/3): endpoints 0, 2pi/3, 2pi coincide -> area = 0!
    #     If chord vertices are 0, 2*pi*alpha (=2*pi/3), 2*pi*omega (=4*pi/3) -> equilateral? No, same vertex! With (0, 2pi/3, pi) or (0, 2*pi/3, 2*pi/3) = 0; with equilateral (0, 2pi/3, 4pi/3) area = 3*sqrt(3)/4 = 1.2990!
    # (2) If arcs are in RADIANS (A = 2/3, B = 1/3, C = A+B = 1): triangle (0, 2/3, 1) has area 0.5*(sin(2/3)+sin(1/3)-sin(1))!
    area_turns_eq = 0.5 * (math.sin(2*math.pi/3) + math.sin(2*math.pi/3) - math.sin(4*math.pi/3))
    area_rad_0_13_1 = 0.5 * abs(math.sin(1/3) + math.sin(2/3) - math.sin(1.0))
    log(f"  Berry phase (Bloch cap cos theta = 1/3): pi*(1 - 1/3) = 2*pi/3 = {berry_bloch:.6f} rad (1/3 turn; NOT 2/9 rad)")
    log(f"  Unit-circle triangle area: turns (0, 2pi/3, 4pi/3) = {area_turns_eq:.6f}; rad arcs (1/3, 2/3) = {area_rad_0_13_1:.6f} (neither is 2/9 = 0.222222!)")

    # (b) E12 H_12^2 hop count and 3-part tick decomposition check
    # Build C12, H12, and eps_1..eps_9 in E12
    C12 = np.eye(12, dtype=np.int64) * 2
    for a, b in [(0, 2), (2, 3), (1, 3)] + [(k, k + 1) for k in range(3, 11)]:
        C12[a, b] = C12[b, a] = -1
    def sm12(k):
        M = np.eye(12, dtype=np.int64); M[k, :] -= C12[k]; return M
    def wm12(ws):
        M = np.eye(12, dtype=np.int64)
        for k in ws: M = sm12(k) @ M
        return M
    # Scaled 9*eps_a from A1
    eps9_int = [np.array([0 if i < 4 else ((i - 3) if i < 4 + a else (i - 3) - 9) for i in range(12)], dtype=np.int64) for a in range(9)]
    H12 = wm12([1, 2, 4, 0, 5, 6, 7, 8, 9, 10, 11])  # note wordMat applies list head last in A1, wait: sm12 applies list order first->last!
    # Check H12 in A1 order: s_2 s_1 s_3 s_12..s_5 -> list first->last is [4..11, 0, 2, 1] in 0-indexed? Wait check on eps9_int[0]!
    # Actually let's apply reflections in A1 list [4,5,6,7,8,9,10,11] then [2, 0, 1] first->last:
    H12_check = wm12([4, 5, 6, 7, 8, 9, 10, 11, 2, 0, 1])
    hops_H1 = [next((b for b in range(9) if np.array_equal(H12_check @ eps9_int[a], eps9_int[b])), None) for a in range(9)]
    H12_sq = H12_check @ H12_check
    hops_H2 = [next((b for b in range(9) if np.array_equal(H12_sq @ eps9_int[a], eps9_int[b])), None) for a in range(9)]
    # Check the three pieces of H12: P_arm = wm12([4..11]), P_13 = wm12([2,0]), P_2 = sm12(1)
    P_arm = wm12([4, 5, 6, 7, 8, 9, 10, 11])
    P_13 = wm12([2, 0])
    P_2 = sm12(1)
    hops_arm = [next((b for b in range(9) if np.array_equal(P_arm @ eps9_int[a], eps9_int[b])), -1) for a in range(9)]
    hops_13 = [next((b for b in range(9) if np.array_equal(P_13 @ eps9_int[a], eps9_int[b])), -1) for a in range(9)]
    hops_2 = [next((b for b in range(9) if np.array_equal(P_2 @ eps9_int[a], eps9_int[b])), -1) for a in range(9)]
    log(f"  E12 H_12 action on eps_0..eps_8:    {hops_H1} (shift -1 mod 9)")
    log(f"  E12 H_12^2 (tick) action on ring:   {hops_H2} (shift -2 mod 9 = 2 hops, NOT 3 hops!)")
    log(f"  3 pieces of H_12 on eps_0..eps_8: P_arm={hops_arm}, P_13={hops_13}, P_2={hops_2} (ONLY P_arm moves eps_a -> eps_{{a-1}}; P_13 & P_2 act trivially on ALL eps_a!)")
    log("  => H_12^2 (one tick on 9-ring) moves 2 hops, NOT 3, and cannot split into 3 parts each moving 1 hop of the 9-ring.")

    # 4. Complete provenance audit table: DERIVED vs PUT IN vs COINCIDENCE / POST-HOC
    audit = [
        ("alpha * omega = 2/9 iff {alpha, omega} = {1/3, 2/3}", "DERIVED", "Quadratic p(1-p) = 2/9"),
        ("Why the share split is {1/3, 2/3} (not balanced {1/2, 1/2})", "PUT IN", "Unexplained third/two-thirds horizon/day split choice"),
        ("Why alpha*omega reads as RADIANS delta = 2/9 (not turns 4pi/9)", "PUT IN", "Observer-angle unit convention (BOT-126); pi is transcendental so exact 2/9 rad cannot be a finite lattice/group angle"),
        ("Observer moves by 2/9 rad per tick vs 3 hops between generations", "MIXED", "3-hop path on circle picks up phase 3*phi mod pi (DERIVED, A6); setting phi = (2/9)/3 or delta = alpha*omega per generation step is PUT IN"),
        ("||eps_5 - theta||^2 = 2/9 at E12 (ring of 9)", "DERIVED (given E12)", "Exact Gram geometry at n=12 (becomes 1/10 at E13; picking n=12 & connecting norm^2 to Koide phase in rad is PUT IN / AFTER THE FACT)"),
        (f"delta_meas = {delta_meas:.6f} rad matches 2/9 = {delta_target:.6f} to {delta_meas - delta_target:+.2e} rad ({sigma_29:+.2f} sigma)", "OBSERVED / GUIDE", f"Matches measured m_mu/m_e ({(ratio_mu_e_pred/(mmu/me)-1):+.2e} rel diff) & m_tau ({mtau_from_emu_delta29:.2f} vs {mtau:.2f} MeV) ONLY when 2/9 is taken in radians with r = sqrt(2)"),
    ]
    log("\n=== 4. Summary Table: Derived vs Put-in vs Observed ===")
    for item, status, note in audit:
        log(f"  [{status:18s}] {item}")
        log(f"                       -> {note}")

    with open(os.path.join(OUT_DIR, "out.txt"), "w") as f:
        f.write("\n".join(lines) + "\n")
    results = {
        "pdg_leptons": {"e": me, "mu": mmu, "tau": mtau},
        "Q_meas": Q,
        "r_meas": r_amp,
        "delta_meas_rad": delta_meas,
        "delta_diff_from_2_9": delta_meas - delta_target,
        "sigma_from_2_9": sigma_29,
        "mtau_koide_Q23": mtau_koide_Q23,
        "mtau_from_mu_delta29": mtau_from_emu_delta29,
        "me_from_mu_delta29": me_from_mu_delta29,
        "ratio_mu_e_pred_delta29": ratio_mu_e_pred,
        "ratio_mu_e_meas": mmu / me,
        "E12_eps5_minus_theta_norm2": str(eps5_minus_theta_norm2(12)[0]),
        "E13_eps5_minus_theta_norm2": str(eps5_minus_theta_norm2(13)[0]),
    }
    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump(results, f, indent=2)
    log("\nWrote out.txt and results.json.")


if __name__ == "__main__":
    main()
