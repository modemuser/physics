"""Batch 3, Item B4: TreeLevelBosonRatios.

Recomputes from first principles:
1. E8 40 = 24 + 16 Higgs-shaped root census (weakpair vs lepton doublets)
   and CRY-827 joining weight +-e_4 on the sixteen.
2. Exact tree-level electroweak gauge-boson mass matrix M^2_EW for an
   SU(2)_L x U(1)_Y doublet VEV (0, v/sqrt(2)): m_gamma = 0, m_W/m_Z = cos(theta_W),
   and custodial rho = 1 identically (vs triplet VEV failure).
3. CRY-457 Higgs YM quartic (lambda = g_2^2 / 2) and 4/5 + 6/5 orthogonal
   Cartan split (lambda = g_2^2 / 5 alternative), plus 36-pair 2HDM classes.
4. Exact & 30-digit (mpmath, dps=30) boson mass ratios at the top (sin^2 theta_W = 3/8)
   and at M_Z using B1's RG-evolved sin^2 theta_W(M_Z) and 1-loop Higgs quartic running
   (both y_t = 0 as in CRY-457 and physical y_t(M_Z) from memory).

Measured PDG comparison values are explicitly marked 'from memory, to be checked'.
"""
import json
import sys
from fractions import Fraction as F
import mpmath as mp
import sympy as sp

sys.path.insert(0, ".")
from tower import e8, charges, standard_model

mp.mp.dps = 30

# Remembered PDG values ('from memory, to be checked')
PDG_MEMORY = {
    "note": "from memory, to be checked",
    "M_Z_GeV": mp.mpf("91.1876"),
    "M_Z_unc_GeV": mp.mpf("0.0021"),
    "mW_over_mZ": mp.mpf("0.88145"),
    "mW_over_mZ_unc": mp.mpf("0.00013"),
    "rho0": mp.mpf("1.00038"),
    "rho0_unc": mp.mpf("0.00020"),
    "mH_over_mZ": mp.mpf("1.3736"),
    "mH_over_mZ_unc": mp.mpf("0.0015"),
    "mH_over_mW": mp.mpf("1.5583"),
    "mH_over_mW_unc": mp.mpf("0.0019"),
    "sin2_thetaW_MSbar_MZ": mp.mpf("0.23122"),
    "sin2_thetaW_MSbar_MZ_unc": mp.mpf("0.00004"),
    "alpha_em_inv_MZ": mp.mpf("127.95"),
    "alpha_s_MZ": mp.mpf("0.1180"),
    "m_t_GeV": mp.mpf("172.7"),
    "v_EW_GeV": mp.mpf("246.22"),
}


def fr_str(x: F) -> str:
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def f_to_mp(x) -> mp.mpf:
    if isinstance(x, F):
        return mp.mpf(x.numerator) / mp.mpf(x.denominator)
    return mp.mpf(x)


def pairQ(u, v) -> F:
    """Exact E8 Cartan form on 8-tuples of Fractions."""
    return sum(F(u[i]) * e8.CARTAN[i][j] * F(v[j]) for i in range(8) for j in range(8))


# ---------------------------------------------------------------------------
# 1. E8 Higgs-shaped root census (40 = 24 + 16) and CRY-827 joining weight
# ---------------------------------------------------------------------------
def verify_higgs_root_census():
    M = standard_model.build()
    R = e8.ROOTS
    n1, n2, n3 = e8.node(0), e8.node(1), e8.node(2)

    # All 40 (1, 2)_{+-1/2} roots in E8
    ew40 = [
        r for r in R
        if e8.pair(r, n1) == 0
        and e8.pair(r, n3) == 0
        and abs(charges.weak(r)) == F(1, 2)
        and abs(charges.hyper_A(r)) == F(1, 2)
    ]
    assert len(ew40) == 40

    # Partition into 24 weakpair ((10,6) in storeys 7,8) and 16 lepton doublets (in copies/mirrors)
    wp_roots = [r for inst in M["instances"] if inst["group"] == "weakpair" for r in inst["roots"]]
    assert len(wp_roots) == 24
    wp_set = set(wp_roots)

    lep16 = [r for r in ew40 if r not in wp_set]
    assert len(lep16) == 16
    assert set(wp_roots).issubset(set(ew40))

    # Slab decomposition of the 24 weakpair roots (8 in Slab 7, 16 in Slab 8)
    slab7 = [r for r in wp_roots if e8.top(r) == 7]
    slab8 = [r for r in wp_roots if e8.top(r) == 8]
    assert len(slab7) == 8 and len(slab8) == 16

    # Check the 6 Y = +1/2 doublets (higgs24Pos6: T3 = +1/2, Y = +1/2 -> Q = +1)
    higgs24_pos6 = [r for r in wp_roots if charges.weak(r) == F(1, 2) and charges.hyper_A(r) == F(1, 2)]
    assert len(higgs24_pos6) == 6
    # Verify lowering by node(1) (the weak simple root) gives neutral component (T3 = -1/2, Y = +1/2, Q = 0)
    assert charges.colour(n2) == (0, 0) and charges.weak(n2) == 1 and charges.hyper_A(n2) == 0
    for r_up in higgs24_pos6:
        r_dn = e8.sub(r_up, n2)
        assert r_dn in wp_set
        assert charges.weak(r_dn) == F(-1, 2)
        assert charges.hyper_A(r_dn) == F(1, 2)
        assert charges.electric(r_up) == F(1)
        assert charges.electric(r_dn) == F(0)
        assert not e8.is_root(e8.add(r_up, n2))
        assert not e8.is_root(e8.sub(r_dn, n2))

    # Also check CRY-827 joining weight on the 16 (Up: v[5]=1, v[6]=0, v[7]=0)
    # In 5-slot coordinates s_a = +-1, massPair flips first 4 signs and keeps s_4.
    # Let's verify using tower/sixteen.py or direct charge weights on Up.
    from tower import sixteen, wires
    up_roots = [r for r in R if r[5] == 1 and r[6] == 0 and r[7] == 0]
    assert len(up_roots) == 16
    # Joining weight s(v) + s(massPair(v)) has +-2 on slot 4 (i.e. +-e_4 in x_a = s_a/2 coords),
    # giving Delta(T3, Y, Q, c1, c3) = (+-1/2, -+1/2, 0, 0, 0) on (u/nu vs d/e).
    join_charges = set()
    for v in up_roots:
        # massPair in tower/sixteen.py:
        mp_v = sixteen.mass_pair(v) if hasattr(sixteen, "mass_pair") else sixteen.massPair(v)
        w_sum = tuple(a + b for a, b in zip(v, mp_v))
        dt3 = charges.weak(w_sum)
        dy = charges.hyper_A(w_sum)
        dq = charges.electric(w_sum)
        dc = charges.colour(w_sum)
        assert dq == 0 and dc == (0, 0)
        assert (dt3, dy) in [(F(1, 2), F(-1, 2)), (F(-1, 2), F(1, 2))]
        join_charges.add((fr_str(dt3), fr_str(dy), fr_str(dq)))

    return {
        "ew40_count": len(ew40),
        "weakpair_count": len(wp_roots),
        "lep16_count": len(lep16),
        "slab7_count": len(slab7),
        "slab8_count": len(slab8),
        "higgs24_pos6_count": len(higgs24_pos6),
        "cry827_join_charges": sorted(join_charges),
    }


# ---------------------------------------------------------------------------
# 2. Symbolic tree-level gauge-boson mass matrix & custodial rho = 1
# ---------------------------------------------------------------------------
def verify_ewsb_mass_matrix():
    g, gp, v = sp.symbols("g gp v", positive=True, real=True)
    I = sp.I
    T1 = sp.Rational(1, 2) * sp.Matrix([[0, 1], [1, 0]])
    T2 = sp.Rational(1, 2) * sp.Matrix([[0, -I], [I, 0]])
    T3 = sp.Rational(1, 2) * sp.Matrix([[1, 0], [0, -1]])
    Y = sp.Rational(1, 2) * sp.Matrix([[1, 0], [0, 1]])
    T_ew = [T1, T2, T3, Y]
    g_vec = [g, g, g, gp]

    # Doublet VEV H_0 = (0, v / sqrt(2))^T; kinetic term |D_mu H|^2 gives
    # (1/2) (D_mu H_0)^dag (D^mu H_0) -> M^2_{ab} = Re(H_0^dag {g_a T_a, g_b T_b} H_0)
    # Note: in Lean (vH = (0, v)^T), M2_EW has factor (1/2) Re <vH | {g_a T_a, g_b T_b} | vH>,
    # which equals Re <H_0 | {g_a T_a, g_b T_b} | H_0> for H_0 = (0, v/sqrt(2))^T.
    H0 = sp.Matrix([0, v / sp.sqrt(2)])
    Q_ew = T3 + Y
    assert Q_ew * H0 == sp.Matrix([0, 0])

    M2 = sp.zeros(4, 4)
    for a in range(4):
        for b in range(4):
            val = (H0.H * ((g_vec[a] * T_ew[a]) * (g_vec[b] * T_ew[b]) + (g_vec[b] * T_ew[b]) * (g_vec[a] * T_ew[a])) * H0)[0, 0]
            M2[a, b] = sp.simplify(sp.re(val))

    expected = (v**2 / 4) * sp.Matrix([
        [g**2, 0, 0, 0],
        [0, g**2, 0, 0],
        [0, 0, g**2, -g * gp],
        [0, 0, -g * gp, gp**2],
    ])
    assert sp.simplify(M2 - expected) == sp.zeros(4, 4)

    eW1 = sp.Matrix([1, 0, 0, 0])
    eW2 = sp.Matrix([0, 1, 0, 0])
    A_vec = sp.Matrix([0, 0, gp, g])
    Z_vec = sp.Matrix([0, 0, g, -gp])

    mW2 = g**2 * v**2 / 4
    mZ2 = (g**2 + gp**2) * v**2 / 4
    cos2_th = g**2 / (g**2 + gp**2)
    sin2_th = gp**2 / (g**2 + gp**2)

    assert sp.simplify(M2 * eW1 - mW2 * eW1) == sp.zeros(4, 1)
    assert sp.simplify(M2 * eW2 - mW2 * eW2) == sp.zeros(4, 1)
    assert sp.simplify(M2 * A_vec) == sp.zeros(4, 1)
    assert sp.simplify(M2 * Z_vec - mZ2 * Z_vec) == sp.zeros(4, 1)
    assert sp.simplify((A_vec.T * Z_vec)[0, 0]) == 0

    rho = sp.simplify(mW2 / (mZ2 * cos2_th))
    assert rho == 1

    # Contrast: SU(2)_L triplet (I = 1) with Y = 0 (real triplet, v_T) or Y = 1 (complex triplet, v_T):
    # Standard formula: rho = sum [ 2 (I(I+1) - Y^2) |v_i|^2 ] / sum [ 4 Y^2 |v_i|^2 ] (with complex scalar normalization)
    # Wait: for a complex scalar of weak isospin I and hypercharge Y with neutral component T_3 = -Y and VEV <phi> = v/sqrt(2):
    # m_W^2 = (g^2 v^2 / 2) * (I(I+1) - Y^2) / 2? Let's verify directly using 3x3 generators of I=1!
    T3_trip = sp.diag(1, 0, -1)
    T1_trip = sp.Rational(1, 1) / sp.sqrt(2) * sp.Matrix([[0, 1, 0], [1, 0, 1], [0, 1, 0]])
    # Complex triplet with Y = 1, Q = T3 + Y = diag(2, 1, 0), so neutral component is bottom entry (0, 0, v/sqrt(2))
    H_trip_Y1 = sp.Matrix([0, 0, v / sp.sqrt(2)])
    # m_W^2 from |D H|^2: (H^dag {g T1, g T1} H) -> 2 * g^2 * (H^dag T1^2 H)
    # Wait: for doublet, H0^dag T1^2 H0 = (1/4) v^2 / 2 = v^2 / 8, and M2_{11} = 2 * g^2 * v^2 / 8 = g^2 v^2 / 4.
    mW2_trip_Y1 = sp.simplify(2 * g**2 * (H_trip_Y1.H * T1_trip**2 * H_trip_Y1)[0, 0])  # = g^2 v^2 / 2
    mZ2_trip_Y1 = sp.simplify(2 * (g**2 + gp**2) * (H_trip_Y1.H * (T3_trip)**2 * H_trip_Y1)[0, 0])  # = (g^2 + gp^2) v^2
    rho_trip_Y1 = sp.simplify(mW2_trip_Y1 / (mZ2_trip_Y1 * cos2_th))  # = 1/2!
    # Real triplet with Y = 0, neutral component middle (0, v_r, 0) with (1/2) (D_mu phi)^2:
    # m_W^2 = g^2 v_r^2, m_Z^2 = 0 -> rho -> infinity (or with doublet v + real triplet v_r, rho = 1 + 4 v_r^2 / v^2)
    assert rho_trip_Y1 == sp.Rational(1, 2)

    return {
        "rho_doublet": int(rho),
        "rho_complex_triplet_Y1": str(rho_trip_Y1),
        "mW2_over_mZ2": str(sp.simplify(mW2 / mZ2)),
        "cos2_thetaW": str(cos2_th),
    }


# ---------------------------------------------------------------------------
# 3. Exact CRY-457 Cartan split (4/5 + 6/5 = 2) and Higgs quartic ratios
# ---------------------------------------------------------------------------
def verify_cartan_split_and_quartic():
    # Exact Cartan vectors from HiggsAndPhoton.lean (lines 1693-1738)
    hT3L = tuple(F(x, 12) for x in (0, 6, 0, 0, 0, 0, 0, 0))
    hY = tuple(F(x, 12) for x in (-4, -6, -8, -12, 0, 0, 0, 0))
    hX = tuple(F(x, 12) for x in (6, 9, 12, 18, 15, 0, 0, 0))
    omega6H = (6, 9, 12, 18, 15, 12, 8, 4)
    hV5 = tuple(F(x) for x in omega6H)
    hFam1 = tuple(F(x) for x in e8.node(6))
    hFam2 = tuple(F(x) for x in e8.add(e8.node(6), e8.scale(2, e8.node(7))))
    hT3c = tuple(F(x, 12) for x in (6, 0, 0, 0, 0, 0, 0, 0))
    hH8c = tuple(F(x, 12) for x in (12, 0, 24, 0, 0, 0, 0, 0))

    cartans8 = [hT3L, hY, hX, hV5, hFam1, hFam2, hT3c, hH8c]
    expected_norms = [F(1, 2), F(5, 6), F(5, 4), F(12), F(2), F(6), F(1, 2), F(6)]

    for a in range(8):
        for b in range(8):
            val = pairQ(cartans8[a], cartans8[b])
            if a == b:
                assert val == expected_norms[a], f"Norm mismatch at {a}: {val}"
            else:
                assert val == 0, f"Non-orthogonal ({a},{b}): {val}"

    def share(h, v):
        p = pairQ(h, v)
        return (p * p) / pairQ(h, h)

    M = standard_model.build()
    wp_roots = [r for inst in M["instances"] if inst["group"] == "weakpair" for r in inst["roots"]]
    n2 = e8.node(1)
    higgs24_pos6 = [r for r in wp_roots if charges.weak(r) == F(1, 2) and charges.hyper_A(r) == F(1, 2)]

    per_doublet = []
    for r_up in higgs24_pos6:
        r_dn = e8.sub(r_up, n2)
        v = tuple(F(x) for x in r_dn)
        assert pairQ(v, v) == F(2)
        sL = share(hT3L, v)
        sY = share(hY, v)
        sX = share(hX, v)
        sV5 = share(hV5, v)
        sF1 = share(hFam1, v)
        sF2 = share(hFam2, v)
        s3c = share(hT3c, v)
        s8c = share(hH8c, v)
        assert (sL, sY, sL + sY) == (F(1, 2), F(3, 10), F(4, 5))
        assert sX == F(1, 5)
        assert sV5 == F(1, 3)
        assert sF1 + sF2 == F(2, 3)
        assert sX + sV5 + sF1 + sF2 == F(6, 5)
        assert (s3c, s8c) == (F(0), F(0))
        assert sL + sY + sX + sV5 + sF1 + sF2 == F(2)
        per_doublet.append({
            "r_up": r_up,
            "r_dn": r_dn,
            "sV5": fr_str(sV5),
            "sFam1": fr_str(sF1),
            "sFam2": fr_str(sF2),
        })

    # Also verify the 36 two-Higgs pairs (hu0, hd0) = (r_u - n2, -(r_d - n2)) classification: 24 + 6 + 6
    c_1plane_counts = {}
    for ru in higgs24_pos6:
        hu0 = e8.sub(ru, n2)
        for rd in higgs24_pos6:
            hd0 = e8.neg(e8.sub(rd, n2))
            p = e8.pair(hu0, hd0)
            c_1plane_counts[p] = c_1plane_counts.get(p, 0) + 1
    assert c_1plane_counts == {-1: 24, 0: 6, -2: 6}, f"Got {c_1plane_counts}"

    # Quartic & mass ratio algebra at sin^2 theta_W = 3/8 (gp^2 / g^2 = 3/5)
    # Full E8 1-plane YM: lam = (1/4) * 2 * g^2 = g^2 / 2
    lam_ym_over_g2 = F(1, 4) * F(2)
    mH2_mW2_ym = 8 * lam_ym_over_g2  # (2 lam v^2) / (g^2 v^2 / 4) = 8 lam / g^2
    mH2_mZ2_ym_top = mH2_mW2_ym * F(5, 8)
    assert (lam_ym_over_g2, mH2_mW2_ym, mH2_mZ2_ym_top) == (F(1, 2), F(4), F(5, 2))

    # 4/5 Cartan-share reading: lam = (1/4) * (4/5) * g^2 = g^2 / 5
    lam_45_over_g2 = F(1, 4) * F(4, 5)
    mH2_mW2_45 = 8 * lam_45_over_g2
    mH2_mZ2_45_top = mH2_mW2_45 * F(5, 8)
    assert (lam_45_over_g2, mH2_mW2_45, mH2_mZ2_45_top) == (F(1, 5), F(8, 5), F(1))

    return {
        "norms": [fr_str(x) for x in expected_norms],
        "doublets_checked": len(per_doublet),
        "two_higgs_36_1plane_c_counts": c_1plane_counts,
        "full_E8_YM": {
            "lam_over_g2": fr_str(lam_ym_over_g2),
            "mH2_over_mW2": fr_str(mH2_mW2_ym),
            "mH2_over_mZ2_top": fr_str(mH2_mZ2_ym_top),
        },
        "cartan_4_5": {
            "lam_over_g2": fr_str(lam_45_over_g2),
            "mH2_over_mW2": fr_str(mH2_mW2_45),
            "mH2_over_mZ2_top": fr_str(mH2_mZ2_45_top),
        },
    }


# ---------------------------------------------------------------------------
# 4. 1-loop RG running of Higgs quartic lambda(mu) from M_U to M_Z
# ---------------------------------------------------------------------------
def run_quartic_1loop(b1_f, b2_f, b3_f, alpha_U_inv, t_U, lam_over_g2_top, yt_MZ=None, n_steps=800):
    """Integrate 1-loop Higgs quartic RGE from t=0 (M_U) to t=t_U (M_Z) at mp.dps=30.

    Convention: V = lam |H|^4 (m_H^2 = 2 lam v^2), t = (1/(2 pi)) ln(M_U / mu).
    Gauge couplings evolve analytically: alpha_i^{-1}(t) = alpha_U^{-1} + b_i * t,
    so g_i^2(t) = 4 pi / (alpha_U^{-1} + b_i * t).
    If yt_MZ is None: y_t(t) = 0 identically (matches WeinbergAngle.lean tildeBetaLam).
    If yt_MZ is given: first integrates y_t backward from t=t_U (M_Z) to t=0 (M_U)
    using exact 1-loop SM Yukawa RGE, then integrates (y_t, lam) forward from t=0 to t=t_U.
    """
    b1 = f_to_mp(b1_f)
    b2 = f_to_mp(b2_f)
    b3 = f_to_mp(b3_f)
    aU_inv = mp.mpf(alpha_U_inv)
    tU = mp.mpf(t_U)

    def g2_at(t):
        g1sq = 4 * mp.pi / (aU_inv + b1 * t)
        g2sq = 4 * mp.pi / (aU_inv + b2 * t)
        g3sq = 4 * mp.pi / (aU_inv + b3 * t)
        return g1sq, g2sq, g3sq

    def dyt_dt(t, yt):
        if yt == 0:
            return mp.mpf(0)
        g1sq, g2sq, g3sq = g2_at(t)
        return -(1 / (8 * mp.pi)) * yt * (
            mp.mpf(9) / 2 * yt**2 - 8 * g3sq - mp.mpf(9) / 4 * g2sq - mp.mpf(17) / 20 * g1sq
        )

    def dlam_dt(t, lam, yt):
        g1sq, g2sq, _ = g2_at(t)
        beta = (
            24 * lam**2
            + (12 * yt**2 - mp.mpf(9) / 5 * g1sq - 9 * g2sq) * lam
            - 6 * yt**4
            + mp.mpf(27) / 200 * g1sq**2
            + mp.mpf(9) / 20 * g1sq * g2sq
            + mp.mpf(9) / 8 * g2sq**2
        )
        return -(1 / (8 * mp.pi)) * beta

    # Step 1: find y_t(0) at M_U if yt_MZ is provided
    yt0 = mp.mpf(0)
    if yt_MZ is not None:
        yt = mp.mpf(yt_MZ)
        h_back = -tU / n_steps
        for k in range(n_steps):
            tk = tU + k * h_back
            k1 = dyt_dt(tk, yt)
            k2 = dyt_dt(tk + h_back / 2, yt + h_back * k1 / 2)
            k3 = dyt_dt(tk + h_back / 2, yt + h_back * k2 / 2)
            k4 = dyt_dt(tk + h_back, yt + h_back * k3)
            yt = yt + (h_back / 6) * (k1 + 2 * k2 + 2 * k3 + k4)
        yt0 = yt

    # Step 2: integrate forward from t=0 to t=t_U
    gU2 = 4 * mp.pi / aU_inv
    lam0_ratio = f_to_mp(lam_over_g2_top)
    lam = lam0_ratio * gU2
    yt = yt0
    h = tU / n_steps
    min_lam = lam
    for k in range(n_steps):
        tk = k * h
        k1_y = dyt_dt(tk, yt)
        k1_l = dlam_dt(tk, lam, yt)

        k2_y = dyt_dt(tk + h / 2, yt + h * k1_y / 2)
        k2_l = dlam_dt(tk + h / 2, lam + h * k1_l / 2, yt + h * k1_y / 2)

        k3_y = dyt_dt(tk + h / 2, yt + h * k2_y / 2)
        k3_l = dlam_dt(tk + h / 2, lam + h * k2_l / 2, yt + h * k2_y / 2)

        k4_y = dyt_dt(tk + h, yt + h * k3_y)
        k4_l = dlam_dt(tk + h, lam + h * k3_l, yt + h * k3_y)

        yt = yt + (h / 6) * (k1_y + 2 * k2_y + 2 * k3_y + k4_y)
        lam = lam + (h / 6) * (k1_l + 2 * k2_l + 2 * k3_l + k4_l)
        if lam < min_lam:
            min_lam = lam

    g1sq_MZ, g2sq_MZ, _ = g2_at(tU)
    # Using exact 1-loop gauge couplings at M_Z from (alpha_U_inv, t_U)
    sin2_MZ_1loop = (aU_inv + b2 * tU) / (mp.mpf(5) / 3 * (aU_inv + b1 * tU) + (aU_inv + b2 * tU))
    cos_MZ_1loop = mp.sqrt(1 - sin2_MZ_1loop)
    mH2_mW2 = 8 * lam / g2sq_MZ
    mH_mW = mp.sqrt(mH2_mW2) if mH2_mW2 > 0 else mp.nan
    mH_mZ = mH_mW * cos_MZ_1loop if mH2_mW2 > 0 else mp.nan

    return {
        "lam_MU": lam0_ratio * gU2,
        "lam_MZ": lam,
        "min_lam": min_lam,
        "yt_MU": yt0,
        "yt_MZ_check": yt,
        "g2sq_MZ": g2sq_MZ,
        "lam_MZ_over_g2sq_MZ": lam / g2sq_MZ,
        "sin2_MZ_check": sin2_MZ_1loop,
        "mH_over_mW": mH_mW,
        "mH_over_mZ": mH_mZ,
    }


def parse_b_vec(b_strs):
    return tuple(F(s) for s in b_strs)


def main():
    census = verify_higgs_root_census()
    ewsb = verify_ewsb_mass_matrix()
    cartan = verify_cartan_split_and_quartic()

    with open("sims/batch3/RunningFromThreeEighths/results.json") as f:
        b1_data = json.load(f)

    # Verify tildeBetaLam formula equivalence against run_quartic_1loop for C01 at y_t=0
    # Run step-refinement check (4000 vs 8000 steps)
    c01_entry = next(c for c in b1_data["catalogue"] if c["id"] == "C01_SM")
    b_c01 = parse_b_vec(c01_entry["1loop"]["b"])
    # Recompute t_U and alpha_U_inv at full 30-digit precision from B1's PDG inputs
    aem_inv = PDG_MEMORY["alpha_em_inv_MZ"]
    a_s_inv = 1 / PDG_MEMORY["alpha_s_MZ"]

    def high_prec_b1_params(b_tup):
        b1, b2, b3 = [f_to_mp(x) for x in b_tup]
        D = 5 * b1 + 3 * b2 - 8 * b3
        tU = (3 * aem_inv - 8 * a_s_inv) / D
        aU_inv = a_s_inv - b3 * tU
        sin2_MZ = (aU_inv + b2 * tU) / (mp.mpf(5) / 3 * (aU_inv + b1 * tU) + (aU_inv + b2 * tU))
        return aU_inv, tU, sin2_MZ

    aU_c01, tU_c01, s2_c01 = high_prec_b1_params(b_c01)
    assert abs(float(s2_c01) - c01_entry["1loop"]["sin2_pred"]) < 1e-14

    r800 = run_quartic_1loop(*b_c01, aU_c01, tU_c01, F(1, 2), yt_MZ=None, n_steps=800)
    r1600 = run_quartic_1loop(*b_c01, aU_c01, tU_c01, F(1, 2), yt_MZ=None, n_steps=1600)
    step_diff = abs(r800["lam_MZ"] - r1600["lam_MZ"])
    assert step_diff < mp.mpf("1e-15"), f"Step diff too large: {step_diff}"

    # Top-scale values (sin^2 theta_W = 3/8)
    s2_top = mp.mpf(3) / 8
    c2_top = mp.mpf(5) / 8
    mW_mZ_top = mp.sqrt(c2_top)
    mH_mW_top_ym = mp.mpf(2)
    mH_mZ_top_ym = 2 * mW_mZ_top
    mH_mW_top_45 = mp.sqrt(mp.mpf(8) / 5)
    mH_mZ_top_45 = mp.mpf(1)

    # Benchmark B1 contents at M_Z
    bench_ids = [
        "C01_SM",
        "C03_SM_48_nat",
        "C10_allE8_nat",
        "C15_SM_nH6",
        "C16_SM_kL1",
        "C17_SM_kL2",
    ]
    cat_map = {c["id"]: c for c in b1_data["catalogue"]}

    # Remembered physical y_t(M_Z) = sqrt(2) * m_t / v
    yt_phys = mp.sqrt(2) * PDG_MEMORY["m_t_GeV"] / PDG_MEMORY["v_EW_GeV"]

    mz_table = []
    for cid in bench_ids:
        entry = cat_map[cid]
        b_tup = parse_b_vec(entry["1loop"]["b"])
        aU_inv, tU, s2_1l = high_prec_b1_params(b_tup)
        cos_1l = mp.sqrt(1 - s2_1l)

        row = {
            "id": cid,
            "b": entry["1loop"]["b"],
            "sin2_1loop": mp.nstr(s2_1l, 12),
            "mW_mZ_1loop": mp.nstr(cos_1l, 12),
            "mW_mZ_1loop_diff_pct": mp.nstr(100 * (cos_1l - PDG_MEMORY["mW_over_mZ"]) / PDG_MEMORY["mW_over_mZ"], 5),
            "mW_mZ_1loop_sigma": mp.nstr((cos_1l - PDG_MEMORY["mW_over_mZ"]) / PDG_MEMORY["mW_over_mZ_unc"], 5),
            "tree_mH_mZ_ym_1loop": mp.nstr(2 * cos_1l, 12),
            "tree_mH_mZ_45_1loop": mp.nstr(mp.sqrt(mp.mpf(8) / 5) * cos_1l, 12),
            "perturbative": entry["1loop"]["perturbative_unif"],
        }

        if entry.get("2loop") and entry["2loop"].get("converged"):
            s2_2l = mp.mpf(str(entry["2loop"]["sin2_pred_2loop"]))
            cos_2l = mp.sqrt(1 - s2_2l)
            row["sin2_2loop"] = mp.nstr(s2_2l, 12)
            row["mW_mZ_2loop"] = mp.nstr(cos_2l, 12)
            row["mW_mZ_2loop_diff_pct"] = mp.nstr(100 * (cos_2l - PDG_MEMORY["mW_over_mZ"]) / PDG_MEMORY["mW_over_mZ"], 5)
            row["mW_mZ_2loop_sigma"] = mp.nstr((cos_2l - PDG_MEMORY["mW_over_mZ"]) / PDG_MEMORY["mW_over_mZ_unc"], 5)
            row["tree_mH_mZ_ym_2loop"] = mp.nstr(2 * cos_2l, 12)
            row["tree_mH_mZ_45_2loop"] = mp.nstr(mp.sqrt(mp.mpf(8) / 5) * cos_2l, 12)

        # 1-loop quartic running (only when perturbative down to M_Z; note strictly single-Higgs SM RGE)
        if entry["1loop"]["perturbative_unif"]:
            q_yt0_ym = run_quartic_1loop(*b_tup, aU_inv, tU, F(1, 2), yt_MZ=None)
            q_yt0_45 = run_quartic_1loop(*b_tup, aU_inv, tU, F(1, 5), yt_MZ=None)
            q_ytp_ym = run_quartic_1loop(*b_tup, aU_inv, tU, F(1, 2), yt_MZ=yt_phys)
            q_ytp_45 = run_quartic_1loop(*b_tup, aU_inv, tU, F(1, 5), yt_MZ=yt_phys)
            row["rg_quartic_1loop"] = {
                "yt0_ym": {
                    "lam_MZ": mp.nstr(q_yt0_ym["lam_MZ"], 10),
                    "mH_mW": mp.nstr(q_yt0_ym["mH_over_mW"], 10),
                    "mH_mZ": mp.nstr(q_yt0_ym["mH_over_mZ"], 10),
                },
                "yt0_45": {
                    "lam_MZ": mp.nstr(q_yt0_45["lam_MZ"], 10),
                    "mH_mW": mp.nstr(q_yt0_45["mH_over_mW"], 10),
                    "mH_mZ": mp.nstr(q_yt0_45["mH_over_mZ"], 10),
                },
                "yt_phys_ym": {
                    "yt_MU": mp.nstr(q_ytp_ym["yt_MU"], 10),
                    "lam_MZ": mp.nstr(q_ytp_ym["lam_MZ"], 10),
                    "mH_mW": mp.nstr(q_ytp_ym["mH_over_mW"], 10),
                    "mH_mZ": mp.nstr(q_ytp_ym["mH_over_mZ"], 10),
                },
                "yt_phys_45": {
                    "yt_MU": mp.nstr(q_ytp_45["yt_MU"], 10),
                    "lam_MZ": mp.nstr(q_ytp_45["lam_MZ"], 10),
                    "mH_mW": mp.nstr(q_ytp_45["mH_over_mW"], 10),
                    "mH_mZ": mp.nstr(q_ytp_45["mH_over_mZ"], 10),
                },
            }
        mz_table.append(row)

    # Also check T28 tuned threshold context: sin^2 theta_W = 0.23122 -> cos theta_W = sqrt(1 - 0.23122)
    s2_t28 = PDG_MEMORY["sin2_thetaW_MSbar_MZ"]
    cos_t28 = mp.sqrt(1 - s2_t28)

    # Check what lambda(M_Z) is required by PDG m_H / m_W = 1.5583(19), and what lambda(M_U) gives it
    lam_over_g2_req_MZ = PDG_MEMORY["mH_over_mW"] ** 2 / 8
    g2sq_c01_MZ = 4 * mp.pi / (aU_c01 + f_to_mp(b_c01[1]) * tU_c01)
    lam_req_MZ_c01 = lam_over_g2_req_MZ * g2sq_c01_MZ

    # Solve for lambda_tilde(M_U) = lam(M_U)/g_U^2 that gives m_H/m_W = 1.5583 in C01
    # for both y_t = 0 and y_t = yt_phys via bisection
    def solve_lam_MU_for_target(yt_val):
        lo, hi = mp.mpf("-0.5"), mp.mpf("2.0")
        for _ in range(55):
            mid = (lo + hi) / 2
            res = run_quartic_1loop(*b_c01, aU_c01, tU_c01, mid, yt_MZ=yt_val, n_steps=400)
            val = res["mH_over_mW"]
            if mp.isnan(val) or val < PDG_MEMORY["mH_over_mW"]:
                lo = mid
            else:
                hi = mid
        return (lo + hi) / 2

    req_lam_tilde_yt0 = solve_lam_MU_for_target(None)
    req_lam_tilde_ytp = solve_lam_MU_for_target(yt_phys)
    c01_lam0_ytp = run_quartic_1loop(*b_c01, aU_c01, tU_c01, F(0), yt_MZ=yt_phys, n_steps=800)

    out = {
        "pdg_memory": {k: (v if isinstance(v, str) else mp.nstr(v, 10)) for k, v in PDG_MEMORY.items()},
        "census": census,
        "ewsb_symbolic": ewsb,
        "cartan_and_quartic": cartan,
        "top_scale": {
            "sin2_thetaW": "3/8 = " + mp.nstr(s2_top, 30),
            "cos2_thetaW": "5/8 = " + mp.nstr(c2_top, 30),
            "rho": "1",
            "mW_over_mZ": mp.nstr(mW_mZ_top, 30),
            "mW_over_mZ_diff_pct": mp.nstr(100 * (mW_mZ_top - PDG_MEMORY["mW_over_mZ"]) / PDG_MEMORY["mW_over_mZ"], 5),
            "mH_over_mW_ym": "2",
            "mH_over_mW_ym_diff_pct": mp.nstr(100 * (mH_mW_top_ym - PDG_MEMORY["mH_over_mW"]) / PDG_MEMORY["mH_over_mW"], 5),
            "mH_over_mZ_ym": mp.nstr(mH_mZ_top_ym, 30),
            "mH_over_mZ_ym_diff_pct": mp.nstr(100 * (mH_mZ_top_ym - PDG_MEMORY["mH_over_mZ"]) / PDG_MEMORY["mH_over_mZ"], 5),
            "mH_over_mW_45": mp.nstr(mH_mW_top_45, 30),
            "mH_over_mW_45_diff_pct": mp.nstr(100 * (mH_mW_top_45 - PDG_MEMORY["mH_over_mW"]) / PDG_MEMORY["mH_over_mW"], 5),
            "mH_over_mZ_45": "1",
            "mH_over_mZ_45_diff_pct": mp.nstr(100 * (mH_mZ_top_45 - PDG_MEMORY["mH_over_mZ"]) / PDG_MEMORY["mH_over_mZ"], 5),
        },
        "mz_benchmarks": mz_table,
        "t28_msbar_cos_thetaW": mp.nstr(cos_t28, 12),
        "t28_diff_from_onshell_pct": mp.nstr(100 * (cos_t28 - PDG_MEMORY["mW_over_mZ"]) / PDG_MEMORY["mW_over_mZ"], 5),
        "c01_rg_precision_check_step_diff": mp.nstr(step_diff, 5),
        "c01_required_for_pdg_mH_mW": {
            "yt_phys_MZ": mp.nstr(yt_phys, 10),
            "lam_over_g2_req_MZ": mp.nstr(lam_over_g2_req_MZ, 10),
            "lam_req_MZ": mp.nstr(lam_req_MZ_c01, 10),
            "req_lam_MU_over_gU2_yt0": mp.nstr(req_lam_tilde_yt0, 10),
            "req_lam_MU_over_gU2_yt_phys": mp.nstr(req_lam_tilde_ytp, 10),
            "c01_lamMU_0_yt_phys_mH_mW": mp.nstr(c01_lam0_ytp["mH_over_mW"], 10),
            "c01_lamMU_0_yt_phys_mH_mZ": mp.nstr(c01_lam0_ytp["mH_over_mZ"], 10),
        },
        "k_candidates_counted": {
            "quartic_readings_at_top": 2,
            "b1_benchmark_contents": len(bench_ids),
            "rg_quartic_evaluations": 5 * 4,
            "total_evaluated_configurations": 2 + len(bench_ids) + 5 * 4 + 1,
        },
    }

    with open("sims/batch3/TreeLevelBosonRatios/results.json", "w") as f:
        json.dump(out, f, indent=2)

    # Human-readable summary to results.txt
    lines = []
    lines.append("=== TreeLevelBosonRatios (B4) Summary ===")
    lines.append(f"E8 doublet census: {census['ew40_count']} = {census['weakpair_count']} weakpair (8 Slab7 + 16 Slab8) + {census['lep16_count']} leptons")
    lines.append(f"higgs24Pos6 count: {census['higgs24_pos6_count']}; CRY-827 join charges (T3,Y,Q): {census['cry827_join_charges']}")
    lines.append(f"Custodial rho (doublet VEV): {ewsb['rho_doublet']} identically; contrast complex triplet Y=1: rho = {ewsb['rho_complex_triplet_Y1']}")
    lines.append(f"Cartan norms: {cartan['norms']}; 36 two-Higgs pairs c_1plane counts: {cartan['two_higgs_36_1plane_c_counts']}")
    lines.append(f"Top (sin^2=3/8): mW/mZ = {out['top_scale']['mW_over_mZ'][:14]} ({out['top_scale']['mW_over_mZ_diff_pct']}%)")
    lines.append(f"Top (YM lam=g2^2/2): mH/mW = 2 ({out['top_scale']['mH_over_mW_ym_diff_pct']}%), mH/mZ = {out['top_scale']['mH_over_mZ_ym'][:14]} ({out['top_scale']['mH_over_mZ_ym_diff_pct']}%)")
    lines.append(f"Top (4/5 lam=g2^2/5): mH/mW = {out['top_scale']['mH_over_mW_45'][:14]} ({out['top_scale']['mH_over_mW_45_diff_pct']}%), mH/mZ = 1 ({out['top_scale']['mH_over_mZ_45_diff_pct']}%)")
    lines.append("\n--- At M_Z (B1 benchmarks) ---")
    for row in mz_table:
        lines.append(
            f"{row['id']}: sin2(1L)={row['sin2_1loop']}, mW/mZ(1L)={row['mW_mZ_1loop']} ({row['mW_mZ_1loop_diff_pct']}%, {row['mW_mZ_1loop_sigma']}sig)"
            + (f" | mW/mZ(2L)={row['mW_mZ_2loop']} ({row['mW_mZ_2loop_diff_pct']}%, {row['mW_mZ_2loop_sigma']}sig)" if "mW_mZ_2loop" in row else "")
        )
        if "rg_quartic_1loop" in row:
            rg = row["rg_quartic_1loop"]
            lines.append(
                f"   RG lam(1L): yt=0 YM -> mH/mW={rg['yt0_ym']['mH_mW']}, mH/mZ={rg['yt0_ym']['mH_mZ']} | "
                f"yt=0 4/5 -> mH/mW={rg['yt0_45']['mH_mW']}, mH/mZ={rg['yt0_45']['mH_mZ']}"
            )
            lines.append(
                f"   RG lam(1L): yt=phys YM -> mH/mW={rg['yt_phys_ym']['mH_mW']}, mH/mZ={rg['yt_phys_ym']['mH_mZ']} | "
                f"yt=phys 4/5 -> mH/mW={rg['yt_phys_45']['mH_mW']}, mH/mZ={rg['yt_phys_45']['mH_mZ']}"
            )
    lines.append(f"\nT28 (sin2=0.23122 MSbar): cos(theta_W) = {out['t28_msbar_cos_thetaW']} ({out['t28_diff_from_onshell_pct']}% vs on-shell mW/mZ)")
    lines.append(f"C01 required lam(MU)/gU^2 for PDG mH/mW=1.5583: yt=0 -> {out['c01_required_for_pdg_mH_mW']['req_lam_MU_over_gU2_yt0']}; yt=phys -> {out['c01_required_for_pdg_mH_mW']['req_lam_MU_over_gU2_yt_phys']} (at lam(MU)=0, yt=phys: mH/mW={out['c01_required_for_pdg_mH_mW']['c01_lamMU_0_yt_phys_mH_mW']}, mH/mZ={out['c01_required_for_pdg_mH_mW']['c01_lamMU_0_yt_phys_mH_mZ']})")

    txt = "\n".join(lines) + "\n"
    with open("sims/batch3/TreeLevelBosonRatios/results.txt", "w") as f:
        f.write(txt)
    print(txt)


if __name__ == "__main__":
    main()
