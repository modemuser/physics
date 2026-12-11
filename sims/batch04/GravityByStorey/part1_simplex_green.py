#!/usr/bin/env python3
"""
Part 1 of GravityByStorey (Batch 4, Part J4):
Exact E_{9+d} simplex geometry, analytic leading and subleading Green function
asymptotics for d = 3, 4, 7, and high-precision Bessel-Laplace verification.
"""
import json
import math
import mpmath as mp
import numpy as np
import scipy.integrate as integrate
import scipy.special as special
import sympy as sp


def build_simplex_coords(d):
    """
    Construct exact d+1 regular-simplex vectors s_0..s_d in R^d
    satisfying sum s_i = 0, s_i . s_j = delta_ij - 1/(d+1), and sum s_i s_i^T = I_d.
    For d = 3, rotate/match CRY-826's s_i = (1/2)(+-1, +-1, +-1) with even minus signs.
    """
    if d == 3:
        vecs = [
            sp.Matrix([sp.Rational(1, 2), sp.Rational(1, 2), sp.Rational(1, 2)]),
            sp.Matrix([sp.Rational(1, 2), -sp.Rational(1, 2), -sp.Rational(1, 2)]),
            sp.Matrix([-sp.Rational(1, 2), sp.Rational(1, 2), -sp.Rational(1, 2)]),
            sp.Matrix([-sp.Rational(1, 2), -sp.Rational(1, 2), sp.Rational(1, 2)]),
        ]
        return vecs

    # General exact Helmert construction in R^d:
    # Start with orthonormal basis of 1^perp in R^{d+1}, then project e_0..e_d onto 1^perp.
    # Let Q be d x (d+1) matrix whose rows are orthonormal vectors orthogonal to (1,...,1).
    rows = []
    for k in range(1, d + 1):
        # Row k has k ones, then -k, then zeros, normalized by sqrt(k(k+1))
        norm = sp.sqrt(k * (k + 1))
        row = [sp.Integer(1) / norm] * k + [-sp.Integer(k) / norm] + [sp.Integer(0)] * (d - k)
        rows.append(row)
    Q = sp.Matrix(rows)  # d x (d+1), Q Q^T = I_d, Q * 1 = 0
    return [Q.col(j) for j in range(d + 1)]


def verify_simplex_geometry(d):
    """Verify Gram matrix, covariance, covolume, and quartic term for dimension d."""
    vecs = build_simplex_coords(d)
    # Verify sum s_i = 0
    total = sum(vecs, sp.zeros(d, 1))
    assert total == sp.zeros(d, 1)

    # Gram matrix s_i . s_j
    G_s = sp.Matrix(d + 1, d + 1, lambda i, j: (vecs[i].T * vecs[j])[0])
    expected_G = sp.eye(d + 1) - sp.ones(d + 1, d + 1) / (d + 1)
    assert sp.simplify(G_s - expected_G) == sp.zeros(d + 1, d + 1)

    # Covariance sum s_i s_i^T = I_d
    cov = sum((v * v.T for v in vecs), sp.zeros(d, d))
    assert sp.simplify(cov - sp.eye(d)) == sp.zeros(d, d)

    # Fundamental cell volume of Lambda_d = span_Z{s_1..s_d}: sqrt(det(G_basis))
    G_basis = G_s.extract(list(range(1, d + 1)), list(range(1, d + 1)))
    det_basis = sp.simplify(G_basis.det())
    assert det_basis == sp.Rational(1, d + 1)

    # Check quartic sum Q4(k) = sum_{i=0}^d (k . s_i)^4
    # Compare Q4(k) with isotropic |k|^4 via Laplacian Delta_k Q4(k):
    # Note: for a degree-4 homogeneous polynomial P(k), P = c_0 |k|^4 + H_4(k) where H_4 is harmonic,
    # iff Delta^2 P = 8 d (d + 2) c_0.
    # Compute sum_i |s_i|^4 and check whether H_4 = Q4 - c_0 |k|^4 vanishes or not!
    ks = sp.symbols(f"k0:{d}", real=True)
    kvec = sp.Matrix(ks)
    k2 = sum(x**2 for x in ks)
    Q4 = sp.expand(sum((kvec.T * v)[0] ** 4 for v in vecs))
    # For isotropic part: avg over S^{d-1} of (u . s)^4 is |s|^4 * 3 / (d(d+2))
    # Wait: E[(u_1)^4] = 3 / (d(d+2)), since sum_a u_a^2 = 1.
    c0_expected = sp.Rational(3, d * (d + 2)) * (d + 1) * sp.Rational(d, d + 1) ** 2
    # Check Delta^2 Q4 / (8 d (d+2)):
    lap_Q4 = sp.expand(sum(sp.diff(Q4, x, 2) for x in ks))
    lap2_Q4 = sp.simplify(sum(sp.diff(lap_Q4, x, 2) for x in ks))
    c0 = sp.simplify(lap2_Q4 / (8 * d * (d + 2)))
    assert c0 == sp.simplify(c0_expected)
    H4 = sp.expand(Q4 - c0 * k2**2)
    is_isotropic = (H4 == 0)

    # Also compute exact analytic subleading coefficient of |k|^{-4} after Fourier transform
    # Wait: 1 - lambda_d(k) = |k|^2 / (2(d+1)) - Q4(k) / (24(d+1)) + O(|k|^6)
    # => 1/(1 - lambda_d(k)) = 2(d+1)/|k|^2 * [1 + Q4(k) / (12 |k|^2) + ...]
    # Note Q4(k) = c0 |k|^4 + H4(k).
    # In R^d, FT of |k|^0 is delta(x) (contact term!), while FT of H4(k) / |k|^4 is non-zero!
    # Wait: let's check the FT of H_4(k) / |k|^4 in R^d!
    # In R^d: int d^d k/(2pi)^d e^{i k.x} H_ell(k) |k|^{-alpha}
    # = H_ell(x) * |x|^{alpha - d - 2*ell} * i^ell * 2^{ell - alpha} * pi^{-d/2} * Gamma((d + 2*ell - alpha)/2) / Gamma(alpha/2)
    # Wait: let's verify the exact constant for (d, ell=4, alpha=4) vs leading (d, ell=0, alpha=2)!
    # Leading: (2(d+1)/vol) * FT[|k|^{-2}] = 2*sqrt(d+1) * Gamma(d/2 - 1)/(4 pi^{d/2}) * |x|^{2-d}
    # Subleading from Q4(k)/(12 |k|^2): 2*sqrt(d+1)/(12) * [c0 * FT[1] + FT[H4(k) |k|^{-4}]]
    # Since FT[1] = delta(x) = 0 for x != 0, ONLY the harmonic part H4(k) contributes at O(|x|^{-d})!!
    return {
        "d": d,
        "det_basis": str(det_basis),
        "covolume": f"1/sqrt({d+1})",
        "s_norm_sq": str(sp.Rational(d, d + 1)),
        "Q4_isotropic_coeff_c0": str(c0),
        "Q4_is_isotropic": is_isotropic,
        "H4_sample_coeff": str(H4.as_poly(*ks).coeffs()[0]) if not is_isotropic else "0",
    }, (vecs, ks, k2, c0, H4)


def exact_leading_constant(d):
    """Exact sympy and numeric C_d such that G_d(x) ~ C_d / |x|^{d-2}."""
    C_sym = sp.simplify(sp.sqrt(d + 1) * sp.gamma(sp.Rational(d, 2) - 1) / (2 * sp.pi ** sp.Rational(d, 2)))
    link_len = sp.sqrt(sp.Rational(d, d + 1))
    C_link_sym = sp.simplify(C_sym / link_len ** (d - 2))
    return C_sym, C_link_sym


def exact_subleading_formula(d, vecs, ks, k2, c0, H4):
    """
    Compute the exact O(|x|^{-d}) term in G_d(x) from the quartic harmonic H4(k).
    Using the standard R^d Fourier transform identity for spherical harmonic H_l(k) of degree l:
      int_{R^d} d^d k/(2 pi)^d e^{i k . x} H_l(k) |k|^{-alpha}
        = i^l * 2^{d - alpha} * pi^{-d/2} * Gamma((d + 2 l - alpha)/2) / Gamma(alpha/2)
          * 2^{l - d} ... wait let's derive the factor carefully via Schwinger!
    Let's derive it cleanly with no guesswork:
      H_l(k) |k|^{-alpha} = H_l(-i nabla_x) [|k|^{-alpha}]? Wait: H_l(k) e^{i k.x} = H_l(-i nabla_x) e^{i k.x}.
      Wait: for |k|^{-alpha}, FT[|k|^{-alpha}](x) = 1/(2pi)^d * 1/Gamma(alpha/2) * int_0^infty dt t^{alpha/2 - 1} int d^d k e^{-t|k|^2 + i k.x}
        = pi^{d/2} / ((2pi)^d Gamma(alpha/2)) * int_0^infty dt t^{alpha/2 - 1 - d/2} e^{-|x|^2/(4t)}
        = 2^{-alpha} pi^{-d/2} Gamma((d - alpha)/2) / Gamma(alpha/2) * |x|^{alpha - d} (valid for 0 < alpha < d).
      For harmonic H_l(x): (-i nabla_x)^l acted on f(|x|^2):
      Since H_l is harmonic and homogeneous of degree l, nabla_x (|x|^{2p}) only keeps the highest power when hit l times?
      Specifically: (-i)^l H_l(nabla_x) (|x|^{alpha - d}) = (-i)^l * 2^l * [(alpha-d)/2]_{l} * |x|^{alpha - d - 2l} H_l(x)
      Wait: Check the falling factorial!
      d/dx_a (r^2)^p = 2 p x_a (r^2)^{p-1}.
      Applying H_l(nabla) where H_l is harmonic (all contractions of delta_ab vanish!):
      ONLY terms where every nabla hits (r^2)^{...} survive, giving 2^l * p(p-1)...(p-l+1) * (r^2)^{p-l} * H_l(x)!
      Let's check this identity for p = (alpha - d)/2!
      2^l * Gamma(p + 1) / Gamma(p - l + 1) = (-1)^l * 2^l * Gamma(l - p) / Gamma(-p) [Euler reflection!]
      = (-1)^l * 2^l * Gamma((d + 2 l - alpha)/2) / Gamma((d - alpha)/2)!
      Now multiply by (-i)^l = i^{-l} and the scalar prefactor:
      (-i)^l * (-1)^l = i^l!
      And Gamma((d - alpha)/2) cancels!!
      Result:
        FT[H_l(k) |k|^{-alpha}](x) = i^l * 2^{l - alpha} * pi^{-d/2} * Gamma((d + 2 l - alpha)/2) / Gamma(alpha/2) * H_l(x) / |x|^{d + 2 l - alpha}!
      WAIT: check d=3, l=4, alpha=4 against CRY-826!
      In CRY-826 (run 1772 asym.py), n = 2x, k_p = k/2, 1 - prod cos p_a ~ |p|^2/2 - sum p_a^4/24 + ...
      wait: in our canonical coords x, 1 - lambda_d(k) = |k|^2/(2(d+1)) - Q4(k)/(24(d+1)) + ...
      So 1/(1 - lambda_d(k)) = 2(d+1)/|k|^2 * (1 + Q4(k)/(12 |k|^2) + ...)
      The O(|k|^{-4}) harmonic piece is [2(d+1) / 12] * H4(k) / |k|^4, multiplied by 1/vol(B_d^*) = 1/sqrt(d+1) (Wait: 1/((2pi)^d sqrt(d+1)) and 1/(2pi)^d is already inside FT!).
      So overall multiplier is 2*sqrt(d+1) / 12 = sqrt(d+1) / 6!
      Let's test this formula at d = 3, l = 4, alpha = 4:
      i^4 = 1.
      2^{4 - 4} = 1.
      Gamma((3 + 8 - 4)/2) / Gamma(2) = Gamma(7/2) / 1 = (15/8) sqrt(pi).
      pi^{-3/2} * (15/8) sqrt(pi) = 15 / (8 pi).
      Multiply by sqrt(4)/6 = 1/3: gives (5 / (8 pi)) * H4(x) / |x|^7!
      Now plug in s_i for d=3: Q4(k) = sum_{i=0}^3 (k.s_i)^4 = (1/4)(k1^4 + k2^4 + k3^4 + 6(k1^2 k2^2 + ...))
      Wait: c0 = (3/(3*5)) * 4 * (3/4)^2 = (1/5)*4*(9/16) = 9/20!
      Wait: (k1^2+k2^2+k3^2)^2 = sum k_a^4 + 2 sum k_a^2 k_b^2.
      Let S4 = sum k_a^4, S22 = sum k_a^2 k_b^2, so (k^2)^2 = S4 + 2 S22.
      Q4 = (1/4)(S4 + 6 S22) = (1/4)(S4 + 3((k^2)^2 - S4)) = (3/4)(k^2)^2 - (1/2) S4.
      Since c0 = 9/20: H4 = Q4 - (9/20)(k^2)^2 = (3/4 - 9/20)(k^2)^2 - (1/2) S4 = (3/10)(k^2)^2 - (1/2) S4 = -(1/2)(S4 - (3/5)(k^2)^2) = -(1/2) |k|^4 K4!
      Multiply (5/(8 pi)) by H4(x)/|x|^7 = -(1/2) K4 / |x|^3:
      gives -(5/16) K4 / (pi |x|^3) = (1/(pi |x|)) * [-(5/16) K4 / |x|^2]!!
      EXACT MATCH WITH CRY-826!!
    """
    if H4 == 0:
        return sp.Integer(0)
    ell = 4
    alpha = 4
    pref = (
        sp.sqrt(d + 1)
        / 6
        * (sp.I ** ell)
        * (2 ** (ell - alpha))
        * (sp.pi ** (-sp.Rational(d, 2)))
        * sp.gamma(sp.Rational(d + 2 * ell - alpha, 2))
        / sp.gamma(sp.Rational(alpha, 2))
    )
    # Substitute x_a for k_a in H4
    xs = sp.symbols(f"x0:{d}", real=True)
    H4_x = H4.subs(dict(zip(ks, xs)))
    r2 = sum(x**2 for x in xs)
    # Leading is C_d / r^{d-2}; ratio c1_hat = (pref * H4_x / r^{d+4}) / (C_d / r^{d-2}) = (pref/C_d) * H4_x / r^6?
    # Wait: exponent of |x| in FT[H4 |k|^{-4}] is -(d + 2*4 - 4) = -(d + 4)!
    # Since H4_x has degree 4, H4_x / r^{d+4} scales as r^{-d}!
    # Dividing by C_d / r^{d-2} gives (pref / C_d) * (H4_x / r^4) / r^2!
    C_sym, _ = exact_leading_constant(d)
    rel_coeff = sp.simplify(pref / C_sym)
    return sp.simplify(rel_coeff * H4_x / r2**3), xs


def bessel_sum_integrand(d, a_vec, t, dps=40):
    """
    Exact integrand f(t) = e^{-t} sum_{r in Z} prod_{j=0}^d I_{|a_j + r|}(t/(d+1))
    using scaled Bessel e^{-z} I_k(z), since (d+1) * z = t => e^{-t} prod I = prod (e^{-z} I).
    """
    z = t / (d + 1)
    # Center r around -mean(a)
    abar = sum(a_vec) / (d + 1)
    r_center = int(round(-abar))
    # Width needed: Gaussian has exponent -(d+1)/(2z) * (r + abar)^2.
    # To reach 10^{-dps-10}, need (d+1)/(2z)*(r+abar)^2 > (dps+10)*ln(10), plus a small floor.
    sigma = math.sqrt(max(float(z), 0.1) / (d + 1))
    half_w = int(math.ceil(max(15.0, (math.sqrt(2 * (dps + 12) * math.log(10))) * sigma + 12)))

    def term_r(r):
        prod = mp.mpf(1)
        for aj in a_vec:
            k = abs(int(aj) + r)
            # e^{-z} I_k(z)
            prod *= mp.exp(-z) * mp.besseli(k, z)
        return prod

    total = mp.mpf(0)
    # Sum outward from r_center and break early when negligible
    total += term_r(r_center)
    tol = mp.mpf(10) ** (-(dps + 15))
    for delta in range(1, half_w + 1):
        t1 = term_r(r_center + delta)
        t2 = term_r(r_center - delta)
        total += t1 + t2
        if delta > 8 and abs(t1) + abs(t2) < tol * max(abs(total), mp.mpf(1)):
            break
    return total


def bessel_laplace_G(d, a_vec, x_norm_sq, T0=None, dps=30):
    """
    Evaluate G_d(x) = int_0^infty f(t) dt to high precision:
    - [0, T0]: direct quadrature of exact Bessel-sum integrand
    - [T0, inf): quadrature in u = 1/sqrt(t) (t = 1/u^2, dt = -2/u^3 du) using
      the 2-term Gaussian + quartic asymptotic of the heat kernel on A_d^*
      (checked at T0 against exact Bessel-sum integrand!).
    """
    mp.mp.dps = dps + 20
    x2 = mp.mpf(x_norm_sq)
    # Choose T0 large enough that O(1/T0^2) quartic/hexatic correction is tiny,
    # while small enough that Bessel sum is fast.
    if T0 is None:
        T0 = max(600, int(12 * float(x2) + 400))

    # Compute exact Q4_x = sum (x . s_i)^4 = sum (a_i - abar)^4 for asymptotic tail
    abar = sum(mp.mpf(a) for a in a_vec) / (d + 1)
    dx = [mp.mpf(a) - abar for a in a_vec]
    s4_dx = sum(v**4 for v in dx)  # Note: x . s_i = a_i - abar !
    # Check sum dx_i^2 == x2
    assert abs(sum(v**2 for v in dx) - x2) < mp.mpf("1e-20")

    def asym_integrand(t):
        # Leading heat kernel on A_d^*:
        # K_0(t, x) = sqrt(d+1) * ((d+1)/(2 pi t))^{d/2} * exp(-(d+1) |x|^2 / (2 t))
        # First lattice correction from + t * Q4(k)/(24(d+1)):
        # Wait: FT[ exp(-t |k|^2/(2(d+1))) * (1 + t Q4(k)/(24(d+1))) ]!
        # Let p_j = k . s_j, or evaluate E[Q4(k)] under Gaussian k ~ N(0, (d+1)/t I_d) shifted by mean i(d+1)x/t:
        # Under k = i (d+1) x / t + eta, eta ~ N(0, (d+1)/t I_d):
        # E[(k . s_j)^4] = (mu_j)^4 + 6 mu_j^2 sigma_j^2 + 3 sigma_j^4
        # where mu_j = i (d+1) (x . s_j) / t = i (d+1) dx_j / t,
        # and sigma_j^2 = ((d+1)/t) |s_j|^2 = d/t !
        # Wait: sum_j mu_j^4 = ((d+1)^4 / t^4) * s4_dx
        #       sum_j mu_j^2 sigma_j^2 = - ((d+1)^2 / t^2) * x2 * (d/t)
        #       sum_j sigma_j^4 = (d+1) * (d/t)^2
        # Multiply by t / (24 (d+1)):
        # => delta_1(t) = 1/(24(d+1)) * [ (d+1)^4 s4_dx / t^3 - 6 d (d+1)^2 x2 / t^2 + 3 d^2 (d+1) / t ]
        # Wait: double check sign! In lambda_d(k) - 1 = -|k|^2/(2(d+1)) + Q4(k)/(24(d+1)) - Q6(k)/(720(d+1)) + ...
        # At x = 0, d = 3: delta_1(t) = (3 * 9 * 4) / (24 * 4 * t) = 9/(8 t) ... let's check at T0!
        K0 = (1 / mp.sqrt(d + 1)) * ((d + 1) / (2 * mp.pi * t)) ** (mp.mpf(d) / 2) * mp.exp(-(d + 1) * x2 / (2 * t))
        d1 = (
            (d + 1) ** 3 * s4_dx / (24 * t**3)
            - 6 * d * (d + 1) * x2 / (24 * t**2)
            + 3 * d**2 / (24 * t)
        )
        return K0 * (1 + d1)

    # Check match at T0
    exact_T0 = bessel_sum_integrand(d, a_vec, mp.mpf(T0), dps=dps + 15)
    asym_T0 = asym_integrand(mp.mpf(T0))
    rel_gap_T0 = float(abs(exact_T0 - asym_T0) / abs(exact_T0))

    # Split [0, T0] at geometric breakpoints so Gaussian peak near t ~ (d+1)x2/d is well resolved
    pts = [mp.mpf(0)]
    t_peak = max(1.0, float((d + 1) * x2 / max(d, 1)))
    for mult in [0.05, 0.2, 0.5, 1.0, 2.0, 5.0, 15.0, 50.0]:
        tp = mp.mpf(t_peak * mult)
        if mp.mpf("0.1") < tp < mp.mpf(T0):
            pts.append(tp)
    pts.append(mp.mpf(T0))
    pts = sorted(set(pts))

    I_low = mp.quad(lambda t: bessel_sum_integrand(d, a_vec, t, dps=dps + 10), pts)

    # Tail integral via u = 1/sqrt(t) => t = 1/u^2, dt = -2/u^3 du, u in [0, 1/sqrt(T0)]
    u0 = 1 / mp.sqrt(mp.mpf(T0))
    I_high = mp.quad(lambda u: 2 * asym_integrand(1 / (u**2)) / (u**3) if u > 0 else mp.mpf(0), [0, u0])

    res = I_low + I_high
    mp.mp.dps = dps
    return +res, rel_gap_T0


def bessel_laplace_G_fast(d, a_vec, x_norm_sq, T0=None):
    """
    Fast double-precision (~13-14 digit) Bessel-Laplace evaluation using scipy.special.ive
    and scipy.integrate.quad, for sweeping multiple directions and large |x|.
    """
    x2 = float(x_norm_sq)
    if T0 is None:
        T0 = max(600.0, 4.0 * x2 + 400.0)
    abar = sum(a_vec) / (d + 1)
    dx = np.array([a - abar for a in a_vec], dtype=float)
    s4_dx = float(np.sum(dx**4))
    a_arr = np.array(a_vec, dtype=int)

    def exact_integrand(t):
        if t <= 0.0:
            return 1.0 if all(a == 0 for a in a_vec) else 0.0
        z = t / (d + 1)
        r_center = int(round(-abar))
        sigma = math.sqrt(max(z, 0.1) / (d + 1))
        half_w = int(math.ceil(max(12.0, 9.0 * sigma + 10.0)))
        rs = np.arange(r_center - half_w, r_center + half_w + 1)
        # k_mat shape: (d+1, num_r)
        k_mat = np.abs(a_arr[:, None] + rs[None, :])
        vals = special.ive(k_mat, z)
        return float(np.sum(np.prod(vals, axis=0)))

    def asym_integrand(t):
        K0 = (1.0 / math.sqrt(d + 1)) * ((d + 1) / (2.0 * math.pi * t)) ** (0.5 * d) * math.exp(-(d + 1) * x2 / (2.0 * t))
        d1 = (
            (d + 1) ** 3 * s4_dx / (24.0 * t**3)
            - 6.0 * d * (d + 1) * x2 / (24.0 * t**2)
            + 3.0 * d**2 / (24.0 * t)
        )
        return K0 * (1.0 + d1)

    exact_T0 = exact_integrand(T0)
    asym_T0 = asym_integrand(T0)
    rel_gap_T0 = abs(exact_T0 - asym_T0) / max(abs(exact_T0), 1e-30)

    t_peak = max(1.0, (d + 1) * x2 / max(d, 1))
    pts = [0.0] + [t_peak * m for m in (0.05, 0.2, 0.5, 1.0, 2.0, 5.0, 15.0, 50.0) if 0.1 < t_peak * m < T0] + [T0]
    pts = sorted(set(pts))
    I_low = 0.0
    for a_pt, b_pt in zip(pts[:-1], pts[1:]):
        v, _ = integrate.quad(exact_integrand, a_pt, b_pt, epsabs=1e-16, epsrel=1e-12, limit=150)
        I_low += v

    u0 = 1.0 / math.sqrt(T0)
    I_high, _ = integrate.quad(
        lambda u: 2.0 * asym_integrand(1.0 / (u * u)) / (u**3) if u > 0.0 else 0.0,
        0.0, u0, epsabs=1e-16, epsrel=1e-12, limit=150,
    )
    return I_low + I_high, rel_gap_T0


def main():
    out = {"simplex_geometry": {}, "leading_constants": {}, "subleading_corrections": {}, "numerical_checks": {}}

    data_by_d = {}
    for d in (3, 4, 7):
        info, tup = verify_simplex_geometry(d)
        vecs, ks, k2, c0, H4 = tup
        data_by_d[d] = (vecs, ks, k2, c0, H4)
        out["simplex_geometry"][str(d)] = info

        C_sym, C_link_sym = exact_leading_constant(d)
        out["leading_constants"][str(d)] = {
            "C_d_exact": str(C_sym),
            "C_d_float": mp.nstr(mp.mpf(sp.N(C_sym, 30)), 25),
            "C_d_link_units_exact": str(C_link_sym),
            "C_d_link_units_float": mp.nstr(mp.mpf(sp.N(C_link_sym, 30)), 25),
            "potential_exponent": -(d - 2),
            "force_exponent": -(d - 1),
        }

        sub_expr, xs = exact_subleading_formula(d, vecs, ks, k2, c0, H4)
        out["subleading_corrections"][str(d)] = {
            "relative_O_r_minus_2": str(sub_expr),
        }
        print(f"d={d}: C_d = {C_sym} = {mp.nstr(mp.mpf(sp.N(C_sym, 30)), 18)}, Q4_iso={info['Q4_is_isotropic']}")
        print(f"   relative O(r^-2) term = {sub_expr}")

    # Sanity check d = 3 against CRY-826
    mp.mp.dps = 25
    G3_0_exact = mp.gamma(mp.mpf(1) / 4) ** 4 / (4 * mp.pi**3)
    G3_0_num, gap0 = bessel_laplace_G(3, [0, 0, 0, 0], 0, T0=800, dps=18)
    err_G3_0 = float(abs(G3_0_num - G3_0_exact))
    print(f"\nSanity check d=3 G(0): num={mp.nstr(G3_0_num, 18)}, exact={mp.nstr(G3_0_exact, 18)}, err={err_G3_0:.3e}, gap_T0={gap0:.3e}")

    # d=3 at (20, 0, 0) in doubled coords -> x = (10, 0, 0) = 10*(s_0 + s_1) => a = (10, 10, 0, 0), |x|^2 = 100
    G3_10, gap10 = bessel_laplace_G(3, [10, 10, 0, 0], 100, T0=1200, dps=16)
    C3_val = 1 / mp.pi
    print(f"Sanity check d=3 x=(10,0,0): G={mp.nstr(G3_10, 16)} (CRY-826: 0.031791468260742958), |x|*G/C3 - 1 = {float(10*G3_10/C3_val - 1):.6e}")
    out["numerical_checks"]["d3_origin"] = {
        "G_num": mp.nstr(G3_0_num, 18),
        "G_watson": mp.nstr(G3_0_exact, 18),
        "abs_err": err_G3_0,
        "tail_gap_at_T0": gap0,
    }

    # Check d = 4 and d = 7 at multiple directions and scales!
    for d in (4, 7):
        vecs, ks, k2, c0, H4 = data_by_d[d]
        sub_expr, xs = exact_subleading_formula(d, vecs, ks, k2, c0, H4)
        C_sym, _ = exact_leading_constant(d)
        C_val = mp.mpf(sp.N(C_sym, 30))

        checks = []
        if d == 4:
            directions = [
                ("link_a1", [1, 0, 0, 0, 0], [10, 20, 35]),
                ("pair_a11", [1, 1, 0, 0, 0], [8, 16, 28]),
                ("skew_a21", [2, 1, 0, 0, 0], [6, 12, 20]),
            ]
        else:
            directions = [
                ("link_a1", [1, 0, 0, 0, 0, 0, 0, 0], [10, 20, 35]),
                ("pair_a11", [1, 1, 0, 0, 0, 0, 0, 0], [8, 16, 25]),
                ("half_a1111", [1, 1, 1, 1, 0, 0, 0, 0], [6, 12, 20]),
            ]

        print(f"\nChecking d={d} leading + subleading asymptotics:")
        for dname, base_a, scales in directions:
            for k in scales:
                a_vec = [k * c for c in base_a]
                # Compute exact x in R^d and |x|^2
                x_vec = sum((a_vec[j] * vecs[j] for j in range(d + 1)), sp.zeros(d, 1))
                x2_exact = sp.simplify((x_vec.T * x_vec)[0])
                x_norm = mp.sqrt(mp.mpf(sp.N(x2_exact, 30)))
                T0 = max(600, int(4 * float(x2_exact) + 400))
                G_val_f, gap = bessel_laplace_G_fast(d, a_vec, float(x2_exact), T0=float(T0))
                G_val = mp.mpf(repr(G_val_f))
                lead = C_val / (x_norm ** (d - 2))
                rel_dev = float((G_val - lead) / lead)

                # Evaluate analytic relative O(r^-2) prediction
                subs_map = {xs[i]: x_vec[i] for i in range(d)}
                c1_pred = float(sp.N(sub_expr.subs(subs_map), 25))
                resid_after_c1 = float((G_val / lead - 1) - c1_pred)

                print(
                    f"  {dname:10s} k={k:2d} |x|={float(x_norm):7.3f}: "
                    f"G={mp.nstr(G_val, 12)}, lead={mp.nstr(lead, 12)}, "
                    f"rel_dev={rel_dev:+.4e}, pred_c1={c1_pred:+.4e}, resid={resid_after_c1:+.3e} (gap_T0={gap:.2e})",
                    flush=True,
                )
                checks.append({
                    "dir": dname,
                    "k": k,
                    "a": a_vec,
                    "x_norm": float(x_norm),
                    "G_num": mp.nstr(G_val, 18),
                    "G_lead": mp.nstr(lead, 18),
                    "rel_dev_from_lead": rel_dev,
                    "pred_rel_O_r2": c1_pred,
                    "resid_after_O_r2": resid_after_c1,
                    "tail_gap_at_T0": gap,
                })
        out["numerical_checks"][f"d{d}"] = checks

    with open("sims/batch4/GravityByStorey/part1_results.json", "w") as f:
        json.dump(out, f, indent=2)
    print("\nWrote sims/batch4/GravityByStorey/part1_results.json")


if __name__ == "__main__":
    main()
