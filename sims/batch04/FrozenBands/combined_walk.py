"""Exact sympy + numpy analysis of the omega=0 and omega=pi frozen bands
of the combined walk V*(k) = Rev * diag(A(k), B(k)) * S8, plus spine audit.
"""
import json
import time
import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix


def reduce_cs(expr, cx, sx, cy, sy, cz, sz):
    """Reduce a polynomial in (cx, sx, cy, sy, cz, sz) modulo ca^2 + sa^2 = 1."""
    q = sp.Poly(sp.expand(expr), sx, sy, sz)
    res = sp.Integer(0)
    for (a, b, c), coeff in q.terms():
        ta = (1 - cx**2)**(a // 2) * (sx if a % 2 else 1)
        tb = (1 - cy**2)**(b // 2) * (sy if b % 2 else 1)
        tc = (1 - cz**2)**(c // 2) * (sz if c % 2 else 1)
        res += coeff * ta * tb * tc
    return sp.expand(res)


def uv_poly_to_cs(p, ux, vx, uy, vy, uz, vz, cx, sx, cy, sy, cz, sz):
    """Convert a degree-(4,4,4) homogeneous polynomial in (ua,va) to (ca,sa)."""
    for ua, va, ca, sa in [(ux, vx, cx, sx), (uy, vy, cy, sy), (uz, vz, cz, sz)]:
        P = sp.Poly(p, ua, va)
        res = sp.Integer(0)
        for (du, _dv), coeff in P.terms():
            if du == 4:
                term = ((1 + ca) / 2)**2
            elif du == 3:
                term = ((1 + ca) / 2) * (sa / 2)
            elif du == 2:
                term = (sa / 2)**2
            elif du == 1:
                term = ((1 - ca) / 2) * (sa / 2)
            else:
                term = ((1 - ca) / 2)**2
            res += coeff * term
        p = sp.expand(res)
    return sp.factor(reduce_cs(16 * p, cx, sx, cy, sy, cz, sz))


def main():
    t0 = time.time()
    out = {}

    # ------------------------------------------------------------------
    # 1. Build V*(k) symbolically from CombinedTick.lean and Walsh basis
    # ------------------------------------------------------------------
    cx, sx, cy, sy, cz, sz, lam = sp.symbols('cx sx cy sy cz sz lam')
    tx, ty, tz = sp.symbols('tx ty tz')
    ux, vx, uy, vy, uz, vz = sp.symbols('ux vx uy vy uz vz')

    Lx = sp.Matrix([[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]])
    Ly = sp.Matrix([[0, 0, -1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, -1, 0, 0]])
    Lz = sp.Matrix([[0, 0, 0, -1], [0, 0, -1, 0], [0, 1, 0, 0], [1, 0, 0, 0]])

    I4 = sp.eye(4)
    Fx = cx * I4 - sx * Lx
    Fy = cy * I4 - sy * Ly
    Fz = cz * I4 - sz * Lz
    A = Fz * Fy * Fx
    B = Fx * Fy * Fz

    S8 = sp.Matrix(8, 8, lambda i, j: sp.Rational(1, 4) - (1 if i == j else 0))
    Rev = sp.Matrix.zeros(8, 8)
    for i in range(4):
        Rev[i, i + 4] = 1
        Rev[i + 4, i] = 1
    Vs = Rev * sp.diag(A, B) * S8

    # Walsh basis from MaxwellFromTheTick.lean: (1_+, 1_-, phi_0, phi_1, phi_2, phi_0^-, phi_1^-, phi_2^-)
    walshRaw = sp.Matrix([
        [1,  1,  1,  1,  1,  1,  1,  1],
        [1,  1,  1,  1, -1, -1, -1, -1],
        [1, -1,  1, -1,  1, -1,  1, -1],
        [1, -1, -1,  1,  1, -1, -1,  1],
        [1,  1, -1, -1,  1,  1, -1, -1],
        [1, -1,  1, -1, -1,  1, -1,  1],
        [1, -1, -1,  1, -1,  1,  1, -1],
        [1,  1, -1, -1, -1, -1,  1,  1],
    ])
    W_walsh = walshRaw / sp.sqrt(8)
    assert W_walsh * W_walsh.T == sp.eye(8)

    Vw = sp.expand(W_walsh * Vs * W_walsh.T)
    VwExp = sp.Matrix([
        [cx*cy*cz, sx*sy*sz, cy*cz*sx, cx*cz*sy, cx*cy*sz, cx*sy*sz, -cy*sx*sz, cz*sx*sy],
        [sx*sy*sz, cx*cy*cz, -cx*sy*sz, cy*sx*sz, -cz*sx*sy, -cy*cz*sx, -cx*cz*sy, -cx*cy*sz],
        [cy*cz*sx, -cx*sy*sz, -cx*cy*cz, -cx*cy*sz, cx*cz*sy, sx*sy*sz, -cz*sx*sy, -cy*sx*sz],
        [cx*cz*sy, cy*sx*sz, cx*cy*sz, -cx*cy*cz, -cy*cz*sx, cz*sx*sy, sx*sy*sz, -cx*sy*sz],
        [cx*cy*sz, -cz*sx*sy, -cx*cz*sy, cy*cz*sx, -cx*cy*cz, cy*sx*sz, cx*sy*sz, sx*sy*sz],
        [-cx*sy*sz, cy*cz*sx, -sx*sy*sz, cz*sx*sy, cy*sx*sz, cx*cy*cz, cx*cy*sz, -cx*cz*sy],
        [cy*sx*sz, cx*cz*sy, -cz*sx*sy, -sx*sy*sz, cx*sy*sz, -cx*cy*sz, cx*cy*cz, cy*cz*sx],
        [-cz*sx*sy, cx*cy*sz, -cy*sx*sz, -cx*sy*sz, -sx*sy*sz, cx*cz*sy, -cy*cz*sx, cx*cy*cz],
    ])
    assert sp.expand(Vw - VwExp) == sp.zeros(8, 8)
    out['walsh_matrix_verified'] = True

    # ------------------------------------------------------------------
    # 2. Exact characteristic polynomial via DomainMatrix over ZZ[tx,ty,tz]
    # ------------------------------------------------------------------
    sub_t = {
        cx: (1 - tx**2) / (1 + tx**2), sx: 2 * tx / (1 + tx**2),
        cy: (1 - ty**2) / (1 + ty**2), sy: 2 * ty / (1 + ty**2),
        cz: (1 - tz**2) / (1 + tz**2), sz: 2 * tz / (1 + tz**2),
    }
    den_t = (1 + tx**2) * (1 + ty**2) * (1 + tz**2)
    Pw_t = sp.expand(den_t * VwExp.subs(sub_t))
    cp_coeffs = DomainMatrix.from_Matrix(Pw_t).charpoly()
    mu = sp.Symbol('mu')
    cp_poly = sum(c.as_expr() * mu**(8 - i) for i, c in enumerate(cp_coeffs))

    C_num = (1 - tx**2) * (1 - ty**2) * (1 - tz**2)
    Pi_num = ((1 - tx**2)**2 - 4*tx**2) * ((1 - ty**2)**2 - 4*ty**2) * ((1 - tz**2)**2 - 4*tz**2)
    target_cp_poly = sp.expand(
        (mu - den_t) * (mu + den_t) * (mu**2 - 2 * C_num * mu + den_t**2) * (mu**4 - 2 * Pi_num * mu**2 + den_t**4)
    )
    assert sp.expand(cp_poly - target_cp_poly) == 0, "Charpoly mismatch!"
    out['charpoly_verified'] = True
    out['charpoly_factors'] = '(lam - 1)*(lam + 1)*(lam^2 - 2*C*lam + 1)*(lam^4 - 2*Pi*lam^2 + 1)'

    # ------------------------------------------------------------------
    # 3. Exact polynomial eigenvectors in (cx, sx, cy, sy, cz, sz)
    # ------------------------------------------------------------------
    vecs_cs = {}
    for name, sign in [('plus', 1), ('minus', -1)]:
        M = Pw_t - sign * den_t * sp.eye(8)
        ns = DomainMatrix.from_Matrix(M).nullspace().to_Matrix().T
        assert ns.shape == (8, 1)
        entries = list(ns)
        g = sp.gcd_list(entries)
        clean = [sp.cancel(e / g) for e in entries]
        cs_list = []
        for e in clean:
            p = sp.expand(e.subs({tx: vx / ux, ty: vy / uy, tz: vz / uz}) * ux**4 * uy**4 * uz**4)
            cs_list.append(uv_poly_to_cs(p, ux, vx, uy, vy, uz, vz, cx, sx, cy, sy, cz, sz))
        g_cs = sp.gcd_list(cs_list)
        v_mat = sp.Matrix([sp.factor(sp.cancel(e / g_cs)) for e in cs_list])
        diff = sp.expand((VwExp - sign * sp.eye(8)) * v_mat)
        assert all(reduce_cs(diff[i], cx, sx, cy, sy, cz, sz) == 0 for i in range(8))
        vecs_cs[name] = v_mat

    vp_cs = vecs_cs['plus']
    vm_cs = vecs_cs['minus']

    np_sq = sp.factor(reduce_cs(sum(vp_cs[i]**2 for i in range(8)), cx, sx, cy, sy, cz, sz))
    nm_sq = sp.factor(reduce_cs(sum(vm_cs[i]**2 for i in range(8)), cx, sx, cy, sy, cz, sz))
    C_cs = cx * cy * cz
    Pi_cs = (2*cx**2 - 1) * (2*cy**2 - 1) * (2*cz**2 - 1)
    assert sp.expand(np_sq - (1 - C_cs) * (1 - Pi_cs)) == 0
    assert sp.expand(nm_sq - (1 + C_cs) * (1 - Pi_cs)) == 0

    vp_link_cs = sp.Matrix([sp.factor(reduce_cs(e, cx, sx, cy, sy, cz, sz)) for e in (walshRaw.T * vp_cs)])
    vm_link_cs = sp.Matrix([sp.factor(reduce_cs(e, cx, sx, cy, sy, cz, sz)) for e in (walshRaw.T * vm_cs)])

    out['vp_walsh_cs'] = [str(e) for e in vp_cs]
    out['vm_walsh_cs'] = [str(e) for e in vm_cs]
    out['vp_link_cs_times_sqrt8'] = [str(e) for e in vp_link_cs]
    out['vm_link_cs_times_sqrt8'] = [str(e) for e in vm_link_cs]
    out['vp_norm_sq'] = '(1 - C)*(1 - Pi)'
    out['vm_norm_sq'] = '(1 + C)*(1 - Pi)'

    # ------------------------------------------------------------------
    # 4. Axes, face diagonals, body diagonals, and high-symmetry points
    # ------------------------------------------------------------------
    # x-axis: ky = kz = 0 => cy=cz=1, sy=sz=0
    vp_ax = sp.Matrix([sp.factor(e.subs({cy: 1, sy: 0, cz: 1, sz: 0})) for e in vp_cs])
    vm_ax = sp.Matrix([sp.factor(e.subs({cy: 1, sy: 0, cz: 1, sz: 0})) for e in vm_cs])
    # Divide out common factor sx on x-axis
    out['vp_x_axis_walsh'] = [str(sp.factor(e / sx)) if e != 0 else '0' for e in vp_ax]
    out['vm_x_axis_walsh'] = [str(sp.factor(e / sx)) if e != 0 else '0' for e in vm_ax]

    # Face diagonal: kx = ky = q, kz = 0 => cx=cy=c, sx=sy=s, cz=1, sz=0
    c, s = sp.symbols('c s')
    vp_face = sp.Matrix([sp.factor(reduce_cs(e.subs({cx: c, cy: c, sx: s, sy: s, cz: 1, sz: 0}), c, s, cy, sy, cz, sz)) for e in vp_cs])
    vm_face = sp.Matrix([sp.factor(reduce_cs(e.subs({cx: c, cy: c, sx: s, sy: s, cz: 1, sz: 0}), c, s, cy, sy, cz, sz)) for e in vm_cs])
    out['vp_face_diag_walsh'] = [str(e) for e in vp_face]
    out['vm_face_diag_walsh'] = [str(e) for e in vm_face]

    # Body diagonal: kx = ky = kz = q => cx=cy=cz=c, sx=sy=sz=s
    vp_body = sp.Matrix([sp.factor(reduce_cs(e.subs({cx: c, cy: c, cz: c, sx: s, sy: s, sz: s}), c, s, cy, sy, cz, sz)) for e in vp_cs])
    vm_body = sp.Matrix([sp.factor(reduce_cs(e.subs({cx: c, cy: c, cz: c, sx: s, sy: s, sz: s}), c, s, cy, sy, cz, sz)) for e in vm_cs])
    out['vp_body_diag_walsh'] = [str(e) for e in vp_body]
    out['vm_body_diag_walsh'] = [str(e) for e in vm_body]

    # High-symmetry points where Pi = 1: (0,0,0), (2pi,0,0), (pi,pi,0)
    hs_points = {
        'origin_(0,0,0)': {cx: 1, sx: 0, cy: 1, sy: 0, cz: 1, sz: 0},
        '(2pi,0,0)': {cx: -1, sx: 0, cy: 1, sy: 0, cz: 1, sz: 0},
        '(pi,pi,0)': {cx: 0, sx: 1, cy: 0, sy: 1, cz: 1, sz: 0},
        '(pi,0,0)': {cx: 0, sx: 1, cy: 1, sy: 0, cz: 1, sz: 0},
        '(pi,pi,pi)': {cx: 0, sx: 1, cy: 0, sy: 1, cz: 0, sz: 1},
    }
    hs_data = {}
    for label, subs in hs_points.items():
        M = VwExp.subs(subs)
        ns_p = [list(r) for r in DomainMatrix.from_Matrix(M - sp.eye(8)).nullspace().to_Matrix().tolist()]
        ns_m = [list(r) for r in DomainMatrix.from_Matrix(M + sp.eye(8)).nullspace().to_Matrix().tolist()]
        hs_data[label] = {
            'dim_plus1': len(ns_p),
            'dim_minus1': len(ns_m),
            'basis_plus1_walsh': [[str(x) for x in r] for r in ns_p],
            'basis_minus1_walsh': [[str(x) for x in r] for r in ns_m],
        }
    out['high_symmetry_bases_walsh'] = hs_data

    # ------------------------------------------------------------------
    # 5. Exact Dirac octet q = (1 - Rev)/2 weight inside frozen bands
    # ------------------------------------------------------------------
    # In Walsh basis, q projects onto indices [1, 5, 6, 7] (1_-, phi_0^-, phi_1^-, phi_2^-).
    q_sq_expr = sp.factor(reduce_cs(vp_cs[1]**2 + vp_cs[5]**2 + vp_cs[6]**2 + vp_cs[7]**2, cx, sx, cy, sy, cz, sz))
    # Note: vp_cs and vm_cs have identical squares on [1, 5, 6, 7]!
    assert sp.expand(q_sq_expr - reduce_cs(vm_cs[1]**2 + vm_cs[5]**2 + vm_cs[6]**2 + vm_cs[7]**2, cx, sx, cy, sy, cz, sz)) == 0
    out['q_weight_numerator_both_bands'] = str(q_sq_expr)

    # ------------------------------------------------------------------
    # 6. Numeric verification: Bloch current, link imbalance, real-space CLS, spine audit
    # ------------------------------------------------------------------
    def Vst_np(k):
        kx, ky, kz = k
        cx_, sx_ = np.cos(kx/2), np.sin(kx/2)
        cy_, sy_ = np.cos(ky/2), np.sin(ky/2)
        cz_, sz_ = np.cos(kz/2), np.sin(kz/2)
        Lx_n = np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]], float)
        Ly_n = np.array([[0,0,-1,0],[0,0,0,1],[1,0,0,0],[0,-1,0,0]], float)
        Lz_n = np.array([[0,0,0,-1],[0,0,-1,0],[0,1,0,0],[1,0,0,0]], float)
        I4_n = np.eye(4)
        Fx_n = cx_*I4_n - sx_*Lx_n
        Fy_n = cy_*I4_n - sy_*Ly_n
        Fz_n = cz_*I4_n - sz_*Lz_n
        A_n = Fz_n @ Fy_n @ Fx_n
        B_n = Fx_n @ Fy_n @ Fz_n
        S8_n = np.ones((8,8))/4.0 - np.eye(8)
        Rev_n = np.block([[np.zeros((4,4)), I4_n], [I4_n, np.zeros((4,4))]])
        return Rev_n @ np.block([[A_n, np.zeros((4,4))], [np.zeros((4,4)), B_n]]) @ S8_n

    special_cases = {}
    test_ks = {
        'generic_(0.3,0.5,0.7)': (0.3, 0.5, 0.7),
        'axis_(1.0,0,0)': (1.0, 0.0, 0.0),
        'face_diag_(1.0,1.0,0)': (1.0, 1.0, 0.0),
        'body_diag_(1.0,1.0,1.0)': (1.0, 1.0, 1.0),
        'origin_(0,0,0)': (0.0, 0.0, 0.0),
        'C_-1_(2pi,0,0)': (2*np.pi, 0.0, 0.0),
        'C_+1_(2pi,2pi,0)': (2*np.pi, 2*np.pi, 0.0),
        'C_-1_(2pi,2pi,2pi)': (2*np.pi, 2*np.pi, 2*np.pi),
        'Pi_+1_C_0_(pi,pi,0)': (np.pi, np.pi, 0.0),
        'Pi_-1_C_0_(pi,0,0)': (np.pi, 0.0, 0.0),
        'Pi_-1_C_0_(pi,pi,pi)': (np.pi, np.pi, np.pi),
    }
    for name, k in test_ks.items():
        ev = np.linalg.eigvals(Vst_np(k))
        np1 = int(np.sum(np.abs(ev - 1) < 1e-9))
        nm1 = int(np.sum(np.abs(ev + 1) < 1e-9))
        C_val = float(np.prod(np.cos(np.array(k)/2)))
        Pi_val = float(np.prod(np.cos(k)))
        special_cases[name] = {'C': round(C_val, 6), 'Pi': round(Pi_val, 6), 'dim_plus1': np1, 'dim_minus1': nm1}
    out['special_momenta_dims'] = special_cases

    # Bloch current (exact analytic dV/dk_a), off-diagonal <vp|Ja|vm>, link imbalance, Walsh weights
    W_walsh_np = np.array(W_walsh.evalf(), dtype=float)
    def dVst_dk_np(k):
        kx, ky, kz = k
        cx_, sx_ = np.cos(kx/2), np.sin(kx/2)
        cy_, sy_ = np.cos(ky/2), np.sin(ky/2)
        cz_, sz_ = np.cos(kz/2), np.sin(kz/2)
        Lx_n = np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]], float)
        Ly_n = np.array([[0,0,-1,0],[0,0,0,1],[1,0,0,0],[0,-1,0,0]], float)
        Lz_n = np.array([[0,0,0,-1],[0,0,-1,0],[0,1,0,0],[1,0,0,0]], float)
        I4_n = np.eye(4)
        Fx_n = cx_*I4_n - sx_*Lx_n; dFx_n = -0.5 * (sx_*I4_n + cx_*Lx_n)
        Fy_n = cy_*I4_n - sy_*Ly_n; dFy_n = -0.5 * (sy_*I4_n + cy_*Ly_n)
        Fz_n = cz_*I4_n - sz_*Lz_n; dFz_n = -0.5 * (sz_*I4_n + cz_*Lz_n)
        dAs = [Fz_n @ Fy_n @ dFx_n, Fz_n @ dFy_n @ Fx_n, dFz_n @ Fy_n @ Fx_n]
        dBs = [dFx_n @ Fy_n @ Fz_n, Fx_n @ dFy_n @ Fz_n, Fx_n @ Fy_n @ dFz_n]
        S8_n = np.ones((8,8))/4.0 - np.eye(8)
        Rev_n = np.block([[np.zeros((4,4)), I4_n], [I4_n, np.zeros((4,4))]])
        return [Rev_n @ np.block([[dAs[a], np.zeros((4,4))], [np.zeros((4,4)), dBs[a]]]) @ S8_n for a in range(3)]

    max_cur_p = 0.0
    max_cur_m = 0.0
    max_cur_pm = 0.0
    max_link_flux_p = 0.0
    max_link_flux_m = 0.0
    rng = np.random.default_rng(1794)
    ks_rand = rng.uniform(-np.pi, np.pi, (30, 3))
    for k in ks_rand:
        V0 = Vst_np(k)
        dVs = dVst_dk_np(k)
        ev, evec = np.linalg.eig(V0)
        vp_num = evec[:, np.argmin(np.abs(ev - 1.0))]
        vm_num = evec[:, np.argmin(np.abs(ev + 1.0))]
        vp_num /= np.linalg.norm(vp_num)
        vm_num /= np.linalg.norm(vm_num)
        for a in range(3):
            Ja = 1j * V0.T @ dVs[a]
            max_cur_p = max(max_cur_p, float(abs(np.vdot(vp_num, Ja @ vp_num))))
            max_cur_m = max(max_cur_m, float(abs(np.vdot(vm_num, Ja @ vm_num))))
            max_cur_pm = max(max_cur_pm, float(abs(np.vdot(vp_num, Ja @ vm_num))))
        max_link_flux_p = max(max_link_flux_p, float(np.max(np.abs(np.abs(vp_num[:4])**2 - np.abs(vp_num[4:])**2))))
        max_link_flux_m = max(max_link_flux_m, float(np.max(np.abs(np.abs(vm_num[:4])**2 - np.abs(vm_num[4:])**2))))

    out['bloch_current_p_max'] = max_cur_p
    out['bloch_current_m_max'] = max_cur_m
    out['bloch_current_pm_offdiag_max'] = max_cur_pm
    out['link_pair_imbalance_p_max'] = max_link_flux_p
    out['link_pair_imbalance_m_max'] = max_link_flux_m

    # Walsh-sector weights on v_+ and v_- at representative k
    sector_weights = {}
    for label, k in [('axis_(1,0,0)', [1.0, 0.0, 0.0]), ('face_(1,1,0)', [1.0, 1.0, 0.0]),
                     ('body_(1,1,1)', [1.0, 1.0, 1.0]), ('generic_(0.3,0.5,0.7)', [0.3, 0.5, 0.7])]:
        Vk = Vst_np(k)
        ev, evec = np.linalg.eig(Vk)
        vp_w = W_walsh_np @ evec[:, np.argmin(np.abs(ev - 1.0))].real
        vm_w = W_walsh_np @ evec[:, np.argmin(np.abs(ev + 1.0))].real
        vp_w /= np.linalg.norm(vp_w); vm_w /= np.linalg.norm(vm_w)
        def sectors(vw):
            return {
                'w_1plus': round(float(vw[0]**2), 6),
                'w_1minus': round(float(vw[1]**2), 6),
                'w_phi': round(float(np.sum(vw[2:5]**2)), 6),
                'w_phi_minus': round(float(np.sum(vw[5:8]**2)), 6),
            }
        sector_weights[label] = {'plus1': sectors(vp_w), 'minus1': sectors(vm_w)}
    out['walsh_sector_weights'] = sector_weights

    # Real-space CLS verification on a periodic 3D half-step lattice Z_M^3 (M = 8)
    # Using exact half-step shift operators T_a^{+1/2} and T_a^{-1/2} on grid spacing 1/2 cube side:
    # F_a(k) = cos(ka/2) I4 - sin(ka/2) La = (I4 - i La)/2 * e^{i ka/2} + (I4 + i La)/2 * e^{-i ka/2}
    # Under Fourier convention psi(k) = sum_X e^{-i (k/2).X} psi(X), shift by +e_a (X -> X - e_a) gives e^{-i ka/2},
    # and shift by -e_a (X -> X + e_a) gives e^{+i ka/2}.
    M_grid = 8
    Lx_n = np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]], complex)
    Ly_n = np.array([[0,0,-1,0],[0,0,0,1],[1,0,0,0],[0,-1,0,0]], complex)
    Lz_n = np.array([[0,0,0,-1],[0,0,-1,0],[0,1,0,0],[1,0,0,0]], complex)
    I4_c = np.eye(4, dtype=complex)
    S8_c = (np.ones((8, 8)) / 4.0 - np.eye(8)).astype(complex)

    def apply_F(psi4, axis, L_mat):
        # psi4 has shape (M, M, M, 4)
        # Under psi(K) = sum_X e^{-i K.X} psi(X):
        # roll(+1) shifts X -> X+1 (factor e^{-i K_a}); roll(-1) shifts X -> X-1 (factor e^{+i K_a}).
        # F_a = cos(K_a) I4 - sin(K_a) L_a = e^{i K_a} (I4 + i L_a)/2 + e^{-i K_a} (I4 - i L_a)/2.
        P_minusK = 0.5 * (I4_c - 1j * L_mat)  # multiplier for e^{-i K_a} -> roll +1 along axis
        P_plusK = 0.5 * (I4_c + 1j * L_mat)   # multiplier for e^{+i K_a} -> roll -1 along axis
        return np.roll(psi4, 1, axis=axis) @ P_minusK.T + np.roll(psi4, -1, axis=axis) @ P_plusK.T

    def apply_Vstar_real(psi8):
        # psi8 has shape (M, M, M, 8)
        flat = psi8.reshape(-1, 8) @ S8_c.T
        s = flat.reshape(M_grid, M_grid, M_grid, 8)
        fwd = s[..., :4]
        bwd = s[..., 4:]
        # A = Fz Fy Fx
        fwd = apply_F(fwd, 0, Lx_n)
        fwd = apply_F(fwd, 1, Ly_n)
        fwd = apply_F(fwd, 2, Lz_n)
        # B = Fx Fy Fz
        bwd = apply_F(bwd, 2, Lz_n)
        bwd = apply_F(bwd, 1, Ly_n)
        bwd = apply_F(bwd, 0, Lx_n)
        # Rev swaps fwd and bwd
        return np.concatenate([bwd, fwd], axis=-1)

    # Build CLS via discrete inverse FFT on M_grid^3 of the exact polynomial vectors vp_link and vm_link!
    vp_fn = sp.lambdify((cx, sx, cy, sy, cz, sz), list(walshRaw.T * vp_cs), 'numpy')
    vm_fn = sp.lambdify((cx, sx, cy, sy, cz, sz), list(walshRaw.T * vm_cs), 'numpy')

    cls_vstar = {}
    grid_idx = np.arange(M_grid)
    K_grid = 2 * np.pi * grid_idx / M_grid  # corresponds to k_a / 2 in [0, 2pi)
    KX, KY, KZ = np.meshgrid(K_grid, K_grid, K_grid, indexing='ij')
    for name, fn, sign in [('plus1', vp_fn, 1.0), ('minus1', vm_fn, -1.0)]:
        vals_k = np.stack(fn(np.cos(KX), np.sin(KX), np.cos(KY), np.sin(KY), np.cos(KZ), np.sin(KZ)), axis=-1)
        # Inverse DFT (centered at (4,4,4) by shifting)
        psi_cls = np.fft.ifftn(vals_k, axes=(0, 1, 2))
        psi_cls = np.roll(psi_cls, shift=(4, 4, 4), axis=(0, 1, 2))
        # Clean floating point noise below 1e-13
        psi_cls[np.abs(psi_cls) < 1e-13] = 0.0
        res = apply_Vstar_real(psi_cls) - sign * psi_cls
        err = float(np.max(np.abs(res)))
        active_sites = int(np.sum(np.any(np.abs(psi_cls) > 1e-12, axis=-1)))
        active_links = int(np.sum(np.abs(psi_cls) > 1e-12))
        # Bounding box around (4,4,4)
        coords = np.argwhere(np.any(np.abs(psi_cls) > 1e-12, axis=-1))
        bbox = [int(coords[:, d].max() - coords[:, d].min() + 1) for d in range(3)]
        max_imag = float(np.max(np.abs(psi_cls.imag)))
        cls_vstar[name] = {
            'eigenvalue_residual_max': err,
            'active_half_step_sites': active_sites,
            'active_link_amplitudes': active_links,
            'bounding_box_half_steps': bbox,
            'max_imag_part': max_imag,
        }
    out['cls_real_space_vstar'] = cls_vstar

    # ------------------------------------------------------------------
    # 7. Spine audit: Maxwell band & Dirac octet q = (1 - Rev)/2
    # ------------------------------------------------------------------
    witness_walsh = (np.eye(8)[3] + 1j * np.eye(8)[4]) / np.sqrt(2)
    witness_link = W_walsh_np.T @ witness_walsh
    V_ax = Vst_np([0.7, 0.0, 0.0])
    ev_ax, evec_ax = np.linalg.eig(V_ax)
    vp_ax_num = evec_ax[:, np.argmin(np.abs(ev_ax - 1.0))]
    vm_ax_num = evec_ax[:, np.argmin(np.abs(ev_ax + 1.0))]
    out['maxwell_witness_overlap_plus1'] = float(abs(np.vdot(vp_ax_num, witness_link)))
    out['maxwell_witness_overlap_minus1'] = float(abs(np.vdot(vm_ax_num, witness_link)))

    Rev_np = np.array(Rev.tolist(), dtype=float)
    q_np = (np.eye(8) - Rev_np) / 2.0
    dirac_audit = {}
    for label, k in [
        ('k_0', [0.0, 0.0, 0.0]),
        ('axis_(1,0,0)', [1.0, 0.0, 0.0]),
        ('face_(1,1,0)', [1.0, 1.0, 0.0]),
        ('body_(1,1,1)', [1.0, 1.0, 1.0]),
        ('generic_(0.3,0.5,0.7)', [0.3, 0.5, 0.7]),
        ('(pi,pi,0)', [np.pi, np.pi, 0.0]),
    ]:
        Vk = Vst_np(k)
        ev, evec = np.linalg.eig(Vk)
        Qp_idx = np.abs(ev - 1.0) < 1e-8
        Qm_idx = np.abs(ev + 1.0) < 1e-8
        Qp_basis, _ = np.linalg.qr(evec[:, Qp_idx])
        Qm_basis, _ = np.linalg.qr(evec[:, Qm_idx])
        Pp = Qp_basis @ Qp_basis.conj().T
        Pm = Qm_basis @ Qm_basis.conj().T
        w_q_p = float(np.trace(q_np @ Pp).real)
        w_q_m = float(np.trace(q_np @ Pm).real)
        dirac_audit[label] = {
            'dim_plus1': int(np.sum(Qp_idx)),
            'dim_minus1': int(np.sum(Qm_idx)),
            'tr_q_Pplus': w_q_p,
            'tr_q_Pminus': w_q_m,
            'frac_of_q_frozen': (w_q_p + w_q_m) / 4.0,
        }
    out['dirac_octet_q_frozen_overlap'] = dirac_audit
    out['elapsed_seconds'] = round(time.time() - t0, 3)

    with open('<local-path>', 'w') as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))


if __name__ == '__main__':
    main()
