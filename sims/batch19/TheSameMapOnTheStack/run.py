import sys
sys.dont_write_bytecode = True
import json
import math
import cmath
import numpy as np

# Build Bourbaki E_n Cartan matrix for n = 8..13
def cartan_En(n):
    G = 2 * np.eye(n, dtype=float)
    edges = [(0, 2), (2, 3), (1, 3), (3, 4)]
    for i in range(4, n - 1):
        edges.append((i, i + 1))
    for i, j in edges:
        G[i, j] = -1.0
        G[j, i] = -1.0
    return G

def coxeter_outward(n):
    G = cartan_En(n)
    # outward order (1-indexed): [4, 2, 3, 5, 1, 6, ..., n] -> 0-indexed: [3, 1, 2, 4, 0, 5, ..., n-1]
    word = [3, 1, 2, 4, 0] + list(range(5, n))
    C = np.eye(n, dtype=float)
    for idx in word:
        S = np.eye(n, dtype=float)
        S[:, idx] -= G[idx, :]  # wait: s_i(e_j) = e_j - <e_j, alpha_i> alpha_i = e_j - G[j, i] e_i
        # Check: in simple-root coordinates v = sum v_j alpha_j, s_i(v) = v - (G v)_i e_i
        S = np.eye(n, dtype=float)
        S[idx, :] -= G[idx, :]
        C = S @ C
    return G, C

# Generate all 240 E8 roots in simple-root coordinates via BFS from simple roots
def e8_roots():
    G8 = cartan_En(8)
    roots = set()
    queue = []
    for i in range(8):
        v = [0]*8
        v[i] = 1
        roots.add(tuple(v))
        queue.append(v)
        vm = [0]*8
        vm[i] = -1
        roots.add(tuple(vm))
        queue.append(vm)
    while queue:
        v = queue.pop()
        va = np.array(v, dtype=int)
        for i in range(8):
            # s_i(va)
            dot = int(G8[i] @ va)
            w = va.copy()
            w[i] -= dot
            wt = tuple(int(x) for x in w)
            if wt not in roots:
                roots.add(wt)
                queue.append(list(wt))
    return np.array(sorted(roots), dtype=float)

roots8 = e8_roots()
assert len(roots8) == 240, f"expected 240, got {len(roots8)}"

# E9 shift f(alpha)
G9, C9 = coxeter_outward(9)
C9_30 = np.linalg.matrix_power(C9, 30)
delta9 = np.array([2, 3, 4, 6, 5, 4, 3, 2, 1], dtype=float)
f_vals = []
for r in roots8:
    r9 = np.zeros(9)
    r9[:8] = r
    diff = C9_30 @ r9 - r9
    f_vals.append(float(round(diff[-1])))
f_vals = np.array(f_vals)

lines = ["=== T8: TheSameMapOnTheStack ==="]
lines.append(f"E8 roots count: {len(roots8)}; E9 f(alpha) range: [{int(f_vals.min())}, {int(f_vals.max())}], zeros: {int(np.sum(f_vals == 0))}")

# Compute exact spectrum and boost-plane projections for n = 8..13
summary_rows = []
for n in range(8, 14):
    G, C = coxeter_outward(n)
    evals, evecs = np.linalg.eig(C)
    mags = np.abs(evals)
    rho_n = float(np.max(mags))
    angles = sorted([math.degrees(abs(cmath.phase(ev))) for ev in evals if abs(abs(ev) - 1.0) < 1e-6])
    # unique positive angles
    uniq_ang = []
    for a in angles:
        if not uniq_ang or abs(a - uniq_ang[-1]) > 1e-4:
            if a > 1e-4:
                uniq_ang.append(a)
    lines.append(f"\nE_{n} (det={9-n}): rho={rho_n:.10f}, ln(rho)={math.log(rho_n):.8f}, M_n=1/(4 ln rho)={(1/(4*math.log(rho_n)) if rho_n>1.0001 else float('inf')):.5f}")
    lines.append(f"  unit-circle half-angles (deg): " + ", ".join(f"{a:.3f}" for a in uniq_ang))

    if n >= 10:
        # Find expanding v_+ and contracting v_- eigenvectors
        idx_p = int(np.argmax(mags))
        idx_m = int(np.argmin(mags))
        vp = np.real(evecs[:, idx_p])
        vm = np.real(evecs[:, idx_m])
        # Normalize so vp[-1] > 0, vm[-1] > 0 and <vp, G vm> = 1 (or -1)
        if vp[-1] < 0: vp = -vp
        if vm[-1] < 0: vm = -vm
        vp = vp / np.linalg.norm(vp)
        vm = vm / np.linalg.norm(vm)
        # Check nullity under G
        np_g = float(vp @ G @ vp)
        nm_g = float(vm @ G @ vm)
        cross_g = float(vp @ G @ vm)
        # Dual projection onto span(vp, vm): c_+ = <r, G vm> / <vp, G vm>, c_- = <r, G vp> / <vm, G vp>
        c_p = (roots8 @ (G[:8, :] @ vm)) / cross_g
        c_m = (roots8 @ (G[:8, :] @ vp)) / cross_g
        # Initial rapidity phi_0 = 0.5 * ln|c_+/c_-|, latitude theta_0 = arcsin(tanh(phi_0))
        phi0 = 0.5 * np.log(np.abs(c_p) / np.abs(c_m))
        u0 = np.tanh(phi0)
        th0 = np.arcsin(u0)
        corr_f_phi0 = float(np.corrcoef(np.abs(f_vals), np.abs(phi0))[0, 1])
        corr_f_u0 = float(np.corrcoef(f_vals, np.sign(c_p)*np.abs(u0))[0, 1])
        # Check C_n^-1 swaps rho <-> 1/rho (and c_+ <-> c_- role under time reversal)
        lines.append(f"  <v+,Gv+>={np_g:.2e}, <v-,Gv->={nm_g:.2e}, <v+,Gv->={cross_g:.6f}")
        lines.append(f"  240 roots on boost plane: min|c+|={np.min(np.abs(c_p)):.5f}, max|c+|={np.max(np.abs(c_p)):.5f}, phi_0 range=[{np.min(phi0):.4f}, {np.max(phi0):.4f}], theta_0 range=[{np.min(th0):.4f}, {np.max(th0):.4f}]")
        lines.append(f"  corr(|f|, |phi_0|) = {corr_f_phi0:+.4f}")
        # Verify u_stack(t) evolution for first root (alpha_1)
        r_n = np.zeros(n); r_n[:8] = roots8[0]
        diffs_u = []
        for t in [1, 5, 10, 20]:
            rt = np.linalg.matrix_power(C, t) @ r_n
            cp_t = float(rt @ G @ vm) / cross_g
            cm_t = float(rt @ G @ vp) / cross_g
            u_num = (abs(cp_t) - abs(cm_t)) / (abs(cp_t) + abs(cm_t))
            u_th = math.tanh(t * math.log(rho_n) + phi0[0])
            diffs_u.append((t, u_num, u_th, abs(u_num - u_th)))
        lines.append("  alpha_1 boost-plane u_stack(t) vs tanh(t ln rho + phi_0): " +
                     ", ".join(f"t={t}: {un:.6f} (err={err:.1e})" for t, un, ut, err in diffs_u))
        summary_rows.append({"n": n, "rho": rho_n, "ln_rho": math.log(rho_n), "M_n": 1/(4*math.log(rho_n))})

M_day = 15.0 / (4.0 * math.pi)
lines.append(f"\nNumber check (not a derivation): 8 pi M = 30 ticks => M_day = 15/(4 pi) = {M_day:.6f}, kappa = pi/15 = {math.pi/15:.6f}")
for row in summary_rows:
    lines.append(f"  E_{row['n']}: M_n = {row['M_n']:.6f} vs M_day = {M_day:.6f} (ratio {row['M_n']/M_day:.4f})")

out = "\n".join(lines) + "\n"
with open("sims/batch19/TheSameMapOnTheStack/out.txt", "w") as f:
    f.write(out)
with open("sims/batch19/TheSameMapOnTheStack/results.json", "w") as f:
    json.dump({"M_day": M_day, "summary": summary_rows}, f, indent=2)
print(out)
