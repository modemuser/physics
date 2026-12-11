"""Exact sympy + numpy analysis of the omega=0 and omega=pi frozen bands
of the 8-link scattering walk W(p) = Rev * D(p) * S8 (and S8 * D(p) * Rev).
"""
import json
import itertools
import numpy as np
import sympy as sp

def main():
    out = {}

    # ------------------------------------------------------------------
    # 1. Exact SymPy Bloch matrix W(p) = Rev * D(p) * S8
    # ------------------------------------------------------------------
    z1, z2, z3, z4, lam = sp.symbols('z1 z2 z3 z4 lam')
    zs = [z1, z2, z3, z4]
    S8 = sp.Matrix(8, 8, lambda i, j: sp.Rational(1, 4) - (1 if i == j else 0))
    Rev = sp.zeros(8, 8)
    for i in range(4):
        Rev[i, i + 4] = 1
        Rev[i + 4, i] = 1
    # D(p) = diag(e^{-i p_1}, ..., e^{-i p_4}, e^{i p_1}, ..., e^{i p_4}) with z_j = e^{i p_j}
    D = sp.diag(*[1 / z for z in zs], *zs)
    W = Rev * D * S8

    # Also the RuleInTimeOnLinks leaving-link form: W_leave = S8 * D_inv * Rev
    # (where f(rev(i, b, x)) brings e^{+i b_sign p_i} to x)
    W_leave = S8 * D.inv() * Rev

    # Characteristic polynomial
    cp = sp.factor((lam * sp.eye(8) - W).det())
    F_expr = sum(z + 1 / z for z in zs) / 8
    target_cp = sp.expand((lam - 1)**3 * (lam + 1)**3 * (lam**2 - 2 * F_expr * lam + 1))
    assert sp.simplify(cp - target_cp) == 0, f"Charpoly mismatch: {cp}"
    out['charpoly_verified'] = True

    # Explicit basis for ker(W - I) and ker(W + I) at generic p
    # Let u_8 = (1,...,1)^T. For any v with sum(v) = 0, S8 v = -v.
    # Then W v = -Rev D v.
    # For +1: -Rev D v = v => v_{j+4} = - (1/z_j) v_j; sum(v) = 0 => sum_j (1 - 1/z_j) v_j = 0.
    # For -1: -Rev D v = -v => v_{j+4} = + (1/z_j) v_j; sum(v) = 0 => sum_j (1 + 1/z_j) v_j = 0.
    def make_pair_vec(j, l, sign):
        # sign = +1 for lambda=+1, sign = -1 for lambda=-1
        # In the forward block: (1 - sign/z_l) e_j - (1 - sign/z_j) e_l
        # Multiply by z_j z_l to make it a polynomial in (z_j, z_l):
        # v_j = z_j (z_l - sign), v_l = -z_l (z_j - sign)
        v = sp.zeros(8, 1)
        v[j] = zs[j] * (zs[l] - sign)
        v[l] = -zs[l] * (zs[j] - sign)
        v[j + 4] = -sign * (1 / zs[j]) * v[j]  # = -sign * (z_l - sign)
        v[l + 4] = -sign * (1 / zs[l]) * v[l]  # = +sign * (z_j - sign)
        return sp.simplify(v)

    u8 = sp.ones(8, 1)
    plus_vecs = [make_pair_vec(0, 1, 1), make_pair_vec(0, 2, 1), make_pair_vec(0, 3, 1)]
    minus_vecs = [make_pair_vec(0, 1, -1), make_pair_vec(0, 2, -1), make_pair_vec(0, 3, -1)]
    # All 6 pairwise vectors (0,1),(0,2),(0,3),(1,2),(1,3),(2,3)
    all_pairs = [(j, l) for j in range(4) for l in range(j + 1, 4)]
    for j, l in all_pairs:
        vp = make_pair_vec(j, l, 1)
        vm = make_pair_vec(j, l, -1)
        assert sp.simplify(W * vp - vp) == sp.zeros(8, 1)
        assert sp.simplify(W * vm + vm) == sp.zeros(8, 1)
        assert sp.simplify((u8.T * vp)[0, 0]) == 0
        assert sp.simplify((u8.T * vm)[0, 0]) == 0

    # Check rank of the 6 pairwise vectors is 3 for generic z
    M_plus = sp.Matrix.hstack(*[make_pair_vec(j, l, 1) for j, l in all_pairs])
    M_minus = sp.Matrix.hstack(*[make_pair_vec(j, l, -1) for j, l in all_pairs])
    sub_generic = {z1: sp.exp(sp.I * sp.Rational(1, 3)), z2: sp.exp(sp.I * sp.Rational(1, 5)),
                   z3: sp.exp(sp.I * sp.Rational(1, 7)), z4: sp.exp(sp.I * sp.Rational(1, 11))}
    assert M_plus.subs(sub_generic).rank() == 3
    assert M_minus.subs(sub_generic).rank() == 3
    out['generic_nullity_plus'] = 3
    out['generic_nullity_minus'] = 3
    out['vertex_sum_on_flat_bands'] = 0

    # Check what happens in the RuleInTime leaving-link basis: W_leave = S8 * D^-1 * Rev
    # Note: S8 * W * S8 = S8 * Rev * D = (Rev * D^-1 * S8)^T = W_leave^T? Let's check exact conjugacy!
    # Since W_leave = S8 D^-1 Rev and W = Rev D S8, S8 W_leave S8 = D^-1 Rev S8 = D^-1 W^T ... wait:
    # W * Rev * D = Rev * D * S8 * Rev * D? No: (S8) * W * S8 = S8 Rev D; wait W_leave = S8 D^-1 Rev,
    # and (Rev D) W_leave (Rev D)^-1 = Rev D S8 D^-1 Rev D Rev = Rev D S8 ... wait:
    # Let T = Rev * D. Notice T * W_leave = Rev * D * S8 * D^-1 * Rev = W * D^-1 * Rev = W * T^-1!
    # Wait: D^-1 * Rev != Rev * D! Because Rev swaps j <-> j+4, so Rev * D * Rev = D^-1!
    # YES! Rev * D * Rev = D^-1 => D^-1 * Rev = Rev * D!
    # Therefore: W_leave = S8 * D^-1 * Rev = S8 * Rev * D = S8 * (Rev * D * S8) * S8 = S8 * W * S8!
    assert sp.simplify(W_leave - S8 * W * S8) == sp.zeros(8, 8)
    out['leaving_arriving_conjugacy'] = 'W_leave = S8 * W * S8'

    # ------------------------------------------------------------------
    # 2. Bloch unitary current J_a(p) = i W(p)^dagger d_{p_a} W(p)
    # ------------------------------------------------------------------
    # In terms of z_a = e^{i p_a}, d/dp_a = i z_a d/dz_a, and W^dagger(z) = W^T(1/z).
    # For unitary W = Rev D S8, J_a = S8 * Ea * S8 (constant, independent of p).
    W_dag_z = W.subs({z: 1 / z for z in zs}).T
    Ja_list = []
    for a in range(4):
        Ja = sp.expand(sp.I * W_dag_z * (sp.I * zs[a] * sp.diff(W, zs[a])))
        Ea = sp.zeros(8, 8)
        Ea[a, a] = 1
        Ea[a + 4, a + 4] = -1
        assert sp.simplify(Ja - S8 * Ea * S8) == sp.zeros(8, 8)
        Ja_list.append(Ja)

    # Check ALL matrix elements of J_a inside the flat bands: <v_i | J_a | v_j> == 0!
    # Conjugation on the unit torus |z_k|=1 sends z_k -> 1/z_k.
    conj_sub = {z: 1 / z for z in zs}
    for sign, vecs in [(1, [make_pair_vec(j, l, 1) for j, l in all_pairs]),
                       (-1, [make_pair_vec(j, l, -1) for j, l in all_pairs])]:
        for a in range(4):
            Ja = Ja_list[a]
            for v1 in vecs:
                v1_dag = v1.subs(conj_sub).T
                for v2 in vecs:
                    mel = sp.expand((v1_dag * Ja * v2)[0, 0])
                    assert mel == 0, f"Nonzero matrix element {mel}"
    out['projected_current_P_Ja_P_identically_zero'] = True

    # What about cross terms between +1 and -1 flat bands?
    # For v1 in +1 and v2 in -1: v1_{a+4} = -e^{-i p_a} v1_a, v2_{a+4} = +e^{-i p_a} v2_a,
    # so v1^*_a v2_a - v1^*_{a+4} v2_{a+4} = 2 v1^*_a v2_a (non-zero off-diagonal transition between +1 and -1,
    # corresponding to staggered oscillation, not steady transport!).

    # ------------------------------------------------------------------
    # 3. Special momenta: F(p) = +1 (p = 0) and F(p) = -1 (p = (pi,pi,pi,pi))
    # ------------------------------------------------------------------
    W_zero = W.subs({z: 1 for z in zs})
    W_pi = W.subs({z: -1 for z in zs})
    ev_zero = W_zero.eigenvects()
    ev_pi = W_pi.eigenvects()
    dims_zero = {str(val): mult for val, mult, _ in ev_zero}
    dims_pi = {str(val): mult for val, mult, _ in ev_pi}
    out['p_zero_eig_dims'] = dims_zero
    out['p_pi_eig_dims'] = dims_pi
    # Also check geometric multiplicity (sum of len(basis)) equals algebraic multiplicity
    assert sum(len(b) for _, _, b in ev_zero) == 8
    assert sum(len(b) for _, _, b in ev_pi) == 8

    # What is the 5D +1 eigenspace at p=0?
    # Note at p=0: u_8 has S8 u_8 = u_8, Rev u_8 = u_8 => W(0) u_8 = u_8!
    # The 4D subspace ker(S8 + I) intersect ker(Rev + I) has dim 3 (v_{j+4} = -v_j AND sum v_j = 0? Wait:
    # if v_{j+4} = -v_j, then sum(v) = 0 AUTOMATICALLY! Wait: dim is 4!)
    # Let's check! If v_{j+4} = -v_j, there is NO constraint on (v_1,v_2,v_3,v_4)!
    # That's 4 dimensions! Plus u_8 gives 5 dimensions!
    # Why did generic p only have 3? Because at generic p, sum_j (1 - e^{-i p_j}) v_j = 0 kills 1 dim,
    # EXCEPT at p = 0 where 1 - e^{-i p_j} = 0 for all j, so the constraint vanishes identically (4 dims) + u_8 (1 dim) = 5 dims!
    # And for -1 at p=0: v_{j+4} = +v_j gives sum_j (1 + 1) v_j = 0 => 3 dims!
    # Symmetrically at p = (pi,pi,pi,pi): 1 + e^{-i pi} = 0, so -1 gets 4 dims + u_8_alt (where u_8_alt = (1,1,1,1,-1,-1,-1,-1)? Wait:
    # at p=(pi,pi,pi,pi), D(pi) = -I_8! Wait: so W(pi) = -Rev * S8 = -W(0)!
    # So the +1 and -1 spaces simply SWAP!
    assert sp.simplify(W_pi + W_zero) == sp.zeros(8, 8)
    out['p_pi_equals_neg_p_zero'] = True

    # Check other points where F(p) = +1 or -1? Since cos p_j <= 1, mean cos p_j = 1 iff all cos p_j = 1 iff all p_j = 0 mod 2pi.
    # Similarly mean cos p_j = -1 iff all p_j = pi mod 2pi.
    # For BCC (nu = 0, p_j = k . s_j):
    # p_j = 0 mod 2pi <=> k in BCC* (reciprocal lattice: even integers with sum=0 mod 4? Wait: k=(2pi,2pi,0) gives
    # k.s_1 = 2pi, k.s_2 = 0, k.s_3 = 0, k.s_4 = -2pi -> all 0 mod 2pi! And k=(2pi,0,0) gives (pi,pi,-pi,-pi) -> all pi mod 2pi!).
    out['bcc_F_plus1_example'] = '(0,0,0) and (2pi,2pi,0)'
    out['bcc_F_minus1_example'] = '(2pi,0,0)'

    # ------------------------------------------------------------------
    # 4. Real-space Compact Localized States (CLSs) on Z^4 and BCC (numeric check)
    # ------------------------------------------------------------------
    # Inverse Fourier transform of make_pair_vec(j, l, sign):
    # v_j(z) = z_j (z_l - sign) = z_j z_l - sign z_j
    # v_l(z) = -z_l (z_j - sign) = -z_j z_l + sign z_l
    # v_{j+4}(z) = -sign (z_l - sign) = -sign z_l + 1
    # v_{l+4}(z) = +sign (z_j - sign) = +sign z_j - 1
    # Remember our Bloch convention: D(p) has e^{-i p_a} = 1/z_a on outgoing link +e_a (arriving at x + e_a on link -(e_a)),
    # Wait: let's match the exact position-space operator of run 1628!
    # In run 1628: U[8*y + (l+4)%8, 8*x + l2] += S8[l, l2] where y = x + link_vec(l).
    # For plane wave psi(x) = e^{i p . x} v:
    # (U psi)(y, (l+4)%8) = sum_{l2} S8[l, l2] e^{i p . (y - link_vec(l))} v[l2]
    # = e^{i p . y} e^{-i p . link_vec(l)} (S8 v)[l] = e^{i p . y} (Rev D(p) S8 v)[(l+4)%8].
    # YES! So z_a = e^{i p_a} means multiplying a mode by z_a corresponds to shifting x -> x - e_a (i.e. support at x with e^{i p . x} * z_a = e^{i p . (x + e_a)}? Wait:
    # psi(x) = sum_p e^{i p . x} v(p) => (z_a v)(p) gives delta at x + e_a = 0, i.e., x = -e_a!
    # Let's build the exact Z^4 torus operator (L=4) and BCC torus operator (L=4) and test the 4-site plaquette CLS directly!
    L = 4
    V4 = L**4
    idx4 = lambda x: ((x[0] % L)*L**3 + (x[1] % L)*L**2 + (x[2] % L)*L + (x[3] % L))
    S8_np = np.ones((8, 8)) / 4.0 - np.eye(8)
    U_z4 = np.zeros((8 * V4, 8 * V4))
    def link_vec(l):
        v = [0, 0, 0, 0]
        v[l % 4] = 1 if l < 4 else -1
        return tuple(v)
    for x in itertools.product(range(L), repeat=4):
        for l in range(8):
            lv = link_vec(l)
            y = tuple((x[a] + lv[a]) % L for a in range(4))
            lm = (l + 4) % 8
            for l2 in range(8):
                U_z4[8 * idx4(y) + lm, 8 * idx4(x) + l2] += S8_np[l, l2]

    def build_plaquette_cls_z4(j, l, sign):
        # Inverse Fourier transform of make_pair_vec(j, l, sign)
        # In Fourier space, coefficient of e^{-i p . x} (wait: if psi(x) = int dp e^{i p . x} v(p),
        # then term c * prod z_a^{n_a} = c * e^{i p . n} contributes c at x = -n).
        # Let's place it around x0 = (1, 1, 1, 1) so no wraparound confusion:
        # Actually let's check both signs of x and verify U_z4 @ psi == sign * psi!
        psi = np.zeros(8 * V4)
        def add_amp(dx, link, val):
            x = tuple((1 + dx[a]) % L for a in range(4))
            psi[8 * idx4(x) + link] += val
        ej = np.zeros(4, int); ej[j] = 1
        el = np.zeros(4, int); el[l] = 1
        # From v_j = z_j z_l - sign z_j -> x = -ej - el (+1), x = -ej (-sign)
        add_amp(-ej - el, j, 1.0)
        add_amp(-ej, j, -sign * 1.0)
        # From v_l = -z_j z_l + sign z_l -> x = -ej - el (-1), x = -el (+sign)
        add_amp(-ej - el, l, -1.0)
        add_amp(-el, l, sign * 1.0)
        # From v_{j+4} = -sign z_l + 1 -> x = -el (-sign), x = 0 (+1)
        add_amp(-el, j + 4, -sign * 1.0)
        add_amp(np.zeros(4, int), j + 4, 1.0)
        # From v_{l+4} = +sign z_j - 1 -> x = -ej (+sign), x = 0 (-1)
        add_amp(-ej, l + 4, sign * 1.0)
        add_amp(np.zeros(4, int), l + 4, -1.0)
        return psi

    cls_checks = {}
    for sign in (+1, -1):
        max_err = 0.0
        for j, l in all_pairs:
            psi = build_plaquette_cls_z4(j, l, sign)
            err = float(np.max(np.abs(U_z4 @ psi - sign * psi)))
            max_err = max(max_err, err)
            assert np.sum(np.abs(psi) > 0) == 8  # strictly 8 links of one 4-cycle!
            # Also check link-by-link square flux on this CLS!
            # Recall: outgoing link d (+e_d) from y arrives at x = y + e_d on link d+4;
            # its reversed twin is outgoing link d+4 (-e_d) from x arriving at y = x - e_d on link d!
            flux_max = 0.0
            for x in itertools.product(range(L), repeat=4):
                for d in range(4):
                    y = tuple((x[a] - (1 if a == d else 0)) % L for a in range(4))
                    amp_in_x = psi[8 * idx4(x) + d + 4]  # arrived at x from y = x - e_d
                    amp_in_y = psi[8 * idx4(y) + d]      # arrived at y from x = y + e_d
                    flux_max = max(flux_max, abs(amp_in_x**2 - amp_in_y**2))
            assert flux_max == 0.0, f"flux_max={flux_max}"
        cls_checks[f'z4_sign_{sign}_max_err'] = max_err
    out['cls_z4_plaquette_checks'] = cls_checks

    # Check BCC torus (L=4, M=8): projection Z^4 -> BCC maps (n1,n2,n3,n4) -> sum n_j s_j,
    # where s = [1/2(1,1,1), 1/2(1,-1,-1), 1/2(-1,1,-1), 1/2(-1,-1,1)].
    # A 4-cycle (0, s_j, s_j + s_l, s_l) on BCC is a non-degenerate 4-link rhombus (plaquette)!
    # Let's verify on BCC torus L=4 (M=8, 2*4^3 = 128 vertices, 1024 links)!
    M_bcc = 2 * L
    pts = [(x, y, z) for x in range(M_bcc) for y in range(M_bcc) for z in range(M_bcc) if x % 2 == y % 2 == z % 2]
    ix_bcc = {p: i for i, p in enumerate(pts)}
    s_vecs = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]  # in units of 1/2 cube side
    links_bcc = s_vecs + [(-a, -b, -c) for (a, b, c) in s_vecs]
    V_bcc = len(pts)
    U_bcc = np.zeros((8 * V_bcc, 8 * V_bcc))
    for p in pts:
        for l in range(8):
            q = tuple((p[a] + links_bcc[l][a]) % M_bcc for a in range(3))
            lm = (l + 4) % 8
            for l2 in range(8):
                U_bcc[8 * ix_bcc[q] + lm, 8 * ix_bcc[p] + l2] += S8_np[l, l2]

    cls_bcc_checks = {}
    for sign in (+1, -1):
        max_err = 0.0
        for j, l in all_pairs:
            psi = np.zeros(8 * V_bcc)
            sj = np.array(s_vecs[j])
            sl = np.array(s_vecs[l])
            def add_bcc(dx, link, val):
                q = tuple((dx[a]) % M_bcc for a in range(3))
                psi[8 * ix_bcc[q] + link] += val
            add_bcc(-sj - sl, j, 1.0)
            add_bcc(-sj, j, -sign * 1.0)
            add_bcc(-sj - sl, l, -1.0)
            add_bcc(-sl, l, sign * 1.0)
            add_bcc(-sl, j + 4, -sign * 1.0)
            add_bcc(np.zeros(3, int), j + 4, 1.0)
            add_bcc(-sj, l + 4, sign * 1.0)
            add_bcc(np.zeros(3, int), l + 4, -1.0)
            err = float(np.max(np.abs(U_bcc @ psi - sign * psi)))
            max_err = max(max_err, err)
            assert np.sum(np.abs(psi) > 0) == 8
        cls_bcc_checks[f'bcc_sign_{sign}_max_err'] = max_err
    out['cls_bcc_plaquette_checks'] = cls_bcc_checks

    # Also check: on BCC torus L=4 (V=128, 2|E|=1024), what are the exact multiplicities of +1 and -1,
    # and what weight does a single-link impulse have on (+1, -1, moving)?
    # Orthogonal projectors onto +1 and -1 via symmetric Hermitian part H = (U + U^T)/2 = cos(omega)
    # For real orthogonal U, H has eigenvalue +1 iff U v = +v, and -1 iff U v = -v.
    H_bcc = 0.5 * (U_bcc + U_bcc.T)
    ew_bcc, ev_bcc_sym = np.linalg.eigh(H_bcc)
    p1_bcc = int(np.sum(ew_bcc > 1.0 - 1e-8))
    m1_bcc = int(np.sum(ew_bcc < -1.0 + 1e-8))
    e0 = np.zeros(8 * V_bcc); e0[0] = 1.0
    Q_plus = ev_bcc_sym[:, ew_bcc > 1.0 - 1e-8]
    Q_minus = ev_bcc_sym[:, ew_bcc < -1.0 + 1e-8]
    w_plus = float(np.sum((Q_plus.T @ e0)**2))
    w_minus = float(np.sum((Q_minus.T @ e0)**2))
    out['bcc_L4_eigs'] = {'V': V_bcc, 'dim': 8 * V_bcc, 'mult_plus1': p1_bcc, 'mult_minus1': m1_bcc,
                          'expected_E_minus_V_plus_2': 3 * V_bcc + 2}
    out['single_link_impulse_weights_bcc_L4'] = {
        'w_plus1': w_plus,
        'w_minus1': w_minus,
        'w_frozen_total': w_plus + w_minus,
        'w_moving': 1.0 - (w_plus + w_minus),
        'exact_infinite_limit_plus1': 3 / 8,
        'exact_infinite_limit_minus1': 3 / 8,
        'exact_infinite_limit_moving': 1 / 4,
    }

    # Check exact single-link impulse weight at generic momentum p:
    # For any generic p, sum of |<e_0 | v_k>|^2 over the 3 orthonormal +1 states and 3 orthonormal -1 states!
    # Actually, in Fourier space, at momentum p, let's check sum_{i=1}^3 |v_i(p)[0]|^2!
    # Wait: the constraint for +1 is <c_+(p), v_fwd> = 0 where c_+(p)_j = 1 - e^{+i p_j} (and v_{j+4} = -e^{-i p_j} v_j).
    # Note |v_{j+4}|^2 = |v_j|^2, so ||v||^2 = 2 ||v_fwd||^2!
    # Thus on the 3D subspace v_fwd perp c_+(p) in C^4, P_+^{fwd} = I_4 - |c_+><c_+| / ||c_+||^2,
    # and the weight of e_0 (which has norm 1 on link 0) in P_+ is (1/2) * (1 - |c_+(p)_0|^2 / ||c_+(p)||^2)!
    # Averaging (1 - |1 - e^{i p_0}|^2 / sum_j |1 - e^{i p_j}|^2) over all 4 directions gives 3/4,
    # and by symmetry of the 4 directions its average over the torus is (1/2) * (1 - 1/4) = 3/8!!
    # EXACT ANALYTIC PROOF of 3/8 on +1, 3/8 on -1, 1/4 on moving!
    w_p_num = []
    w_m_num = []
    rng = np.random.default_rng(42)
    Rev_np = np.array(Rev.tolist(), dtype=float)
    for _ in range(200):
        p = rng.uniform(-np.pi, np.pi, 4)
        D_np = np.diag(np.concatenate([np.exp(-1j * p), np.exp(1j * p)]))
        Wp_np = Rev_np @ D_np @ S8_np
        evals, evecs = np.linalg.eig(Wp_np)
        Qp, _ = np.linalg.qr(evecs[:, np.abs(evals - 1) < 1e-8])
        Qm, _ = np.linalg.qr(evecs[:, np.abs(evals + 1) < 1e-8])
        w_p_num.append(np.sum(np.abs(Qp[0, :])**2))
        w_m_num.append(np.abs(Qm[0, :]).dot(np.abs(Qm[0, :]).conj()))
    out['single_link_bloch_avg_plus1'] = float(np.mean(w_p_num))
    out['single_link_bloch_avg_minus1'] = float(np.mean(w_m_num).real)

    # ------------------------------------------------------------------
    # 5. Plane waves of spine/quantum-equations.md (Klein-Gordon / Schrodinger)
    # ------------------------------------------------------------------
    # In RuleInTime, a plane wave of the vertex sum p(x) = u_8^T f(x) satisfies cos(omega) = F(p).
    # For any generic p (F(p) != +-1), what is the vertex sum u_8^T v for the 2 moving eigenvectors?
    # Since u_8 is orthogonal to the 6 flat bands, u_8 lies COMPLETELY inside the 2D moving subspace!
    # Therefore, ANY moving eigenstate (lambda = e^{+-i omega}, F != +-1) has zero overlap with ker(W +- I),
    # and conversely ANY state in the 6 flat bands has u_8^T v = 0 (invisible to vertex sum p(x))!
    # Wait: what is the explicit projection of u_8 onto the two moving eigenvectors e^{+i omega} and e^{-i omega}?
    # Let's compute W(p) u_8 and W(p)^{-1} u_8 in sympy!
    # S8 u_8 = u_8, so W(p) u_8 = Rev D(p) u_8.
    # Let w = W(p) u_8 = (z_1,...,z_4, 1/z_1,...,1/z_4)^T.
    # Notice <u_8 | w> = sum_j (z_j + 1/z_j) = 8 F(p), and ||u_8||^2 = 8, ||w||^2 = 8.
    # Let's check W(p) w = Rev D(p) S8 w!
    # S8 w = (1/4)(u_8^T w) u_8 - w = 2 F u_8 - w.
    # Rev D(p) w = u_8! (Because Rev swaps j <-> j+4 and D(p) multiplies z_j by 1/z_j and 1/z_{j+4} by z_j!)
    # Therefore: W(p)^2 u_8 = W(p) w = 2 F(p) w - u_8 = 2 F(p) W(p) u_8 - u_8 !!
    w_vec = W * u8
    assert sp.simplify(W * w_vec - (2 * F_expr * w_vec - u8)) == sp.zeros(8, 1)
    out['moving_2d_invariant_plane_identity'] = 'W^2 u_8 - 2 F W u_8 + u_8 = 0'

    # ------------------------------------------------------------------
    # 6. Also check the 4-link tetrahedral moving-shift walk from run1793/partA1.py
    # ------------------------------------------------------------------
    # In run1793/partA1.py: d=4, G = (1/2) J_4 - I_4, shift x -> x + s_j (NO Rev), so W_tet(k) = D_4(k) G_4
    # where D_4(k) = diag(e^{-i k . s_j}).
    D4 = sp.diag(1/z1, 1/z2, 1/z3, 1/z4)
    G4 = sp.Matrix(4, 4, lambda i, j: sp.Rational(1, 2) - (1 if i == j else 0))
    W_tet = D4 * G4
    cp_tet = sp.factor((lam * sp.eye(4) - W_tet).det())
    out['tetrahedral_4link_moving_shift_charpoly'] = str(cp_tet)
    # Note: W_tet has only 2 flat bands? Wait: let's see what cp_tet factors into!

    # ------------------------------------------------------------------
    # 7. Z_3^4 (odd L) vs Z_4^4 (even L) multiplicities & CRY-817 2-slit check
    # ------------------------------------------------------------------
    # Build Z_3^4 (V = 81, dim = 648) to verify bipartite vs non-bipartite flat-band counts:
    L3 = 3
    V3 = L3**4
    idx3 = lambda x: ((x[0] % L3)*L3**3 + (x[1] % L3)*L3**2 + (x[2] % L3)*L3 + (x[3] % L3))
    U_z3 = np.zeros((8 * V3, 8 * V3))
    for x in itertools.product(range(L3), repeat=4):
        for l in range(8):
            lv = link_vec(l)
            y = tuple((x[a] + lv[a]) % L3 for a in range(4))
            lm = (l + 4) % 8
            for l2 in range(8):
                U_z3[8 * idx3(y) + lm, 8 * idx3(x) + l2] += S8_np[l, l2]
    ew_z3 = np.linalg.eigvalsh(0.5 * (U_z3 + U_z3.T))
    out['z3_nonbipartite_eigs'] = {
        'V': V3,
        'E': 4 * V3,
        'mult_plus1': int(np.sum(ew_z3 > 1.0 - 1e-8)),
        'mult_minus1': int(np.sum(ew_z3 < -1.0 + 1e-8)),
        'expected_plus1_E_minus_V_plus_2': 3 * V3 + 2,
        'expected_minus1_E_minus_V': 3 * V3,
    }

    # CRY-817 2-slit interference on Z_4^4 (L=4): unit amplitude on link 0 at origin (0,0,0,0),
    # screen after 1 step keeping two single links, then 2 more steps.
    # On Z_4^4, decompose single-link impulse & slit states into (+1, -1, moving) via eigh((U + U^T)/2):
    ew_z4, ev_z4 = np.linalg.eigh(0.5 * (U_z4 + U_z4.T))
    Qp_z4 = ev_z4[:, ew_z4 > 1.0 - 1e-8]
    Qm_z4 = ev_z4[:, ew_z4 < -1.0 + 1e-8]
    e0_z4 = np.zeros(8 * V4); e0_z4[0] = 1.0
    after_1 = U_z4 @ e0_z4
    nz_links = np.where(np.abs(after_1) > 1e-12)[0]
    s_main = int(nz_links[0])   # amp +1/4 (reproduces CRY-817 dark=-3/64, bright=+1/64)
    s_other = int(nz_links[1])  # amp +1/4
    g1 = np.zeros(8 * V4); g1[s_main] = after_1[s_main]
    g2 = np.zeros(8 * V4); g2[s_other] = after_1[s_other]
    A1_vec = U_z4 @ (U_z4 @ g1)
    A2_vec = U_z4 @ (U_z4 @ g2)
    # Also project g1, g2 onto frozen (+1, -1) vs moving:
    P_froz = Qp_z4 @ Qp_z4.T + Qm_z4 @ Qm_z4.T
    g1_f = P_froz @ g1; g1_m = g1 - g1_f
    g2_f = P_froz @ g2; g2_m = g2 - g2_f
    A1_f = U_z4 @ (U_z4 @ g1_f); A1_m = U_z4 @ (U_z4 @ g1_m)
    A2_f = U_z4 @ (U_z4 @ g2_f); A2_m = U_z4 @ (U_z4 @ g2_m)
    # Find a destructive link (A1=-3/64, A2=1/64) and a constructive link (A1=A2=1/64 or -3/64):
    dark_idx = int(np.where((np.abs(A1_vec + 3/64) < 1e-12) & (np.abs(A2_vec - 1/64) < 1e-12))[0][0])
    bright_idx = int(np.where((np.abs(A1_vec - 1/64) < 1e-12) & (np.abs(A2_vec - 1/64) < 1e-12))[0][0])
    out['cry817_two_slit_z4'] = {
        'slit_frozen_norm_frac': float(np.sum(np.abs(g1_f)**2) / np.sum(np.abs(g1)**2)),
        'dark_link': {
            'A1': float(A1_vec[dark_idx]), 'A2': float(A2_vec[dark_idx]),
            'A1_frozen': float(A1_f[dark_idx].real), 'A1_moving': float(A1_m[dark_idx].real),
            'A2_frozen': float(A2_f[dark_idx].real), 'A2_moving': float(A2_m[dark_idx].real),
        },
        'bright_link': {
            'A1': float(A1_vec[bright_idx]), 'A2': float(A2_vec[bright_idx]),
            'A1_frozen': float(A1_f[bright_idx].real), 'A1_moving': float(A1_m[bright_idx].real),
            'A2_frozen': float(A2_f[bright_idx].real), 'A2_moving': float(A2_m[bright_idx].real),
        },
    }

    with open('<local-path>', 'w') as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))

if __name__ == '__main__':
    main()
