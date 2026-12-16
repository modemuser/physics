"""Two bodies at first post-Newtonian order: each rides the other's excess, on the plain geodesic (CRY-2066, CRY-1803,
CRY-1797; put-ins CRY-2069; runs 2128, 2132, 2236 hold the lab notes). Exact (sympy); units G = c = 1.

The excess a body reads is the far view of the other's counts, written on the clock and the ruler of
physics.observer.spacetime.gravity (u = U/2 the harmonic excess, U = M/rho):

    N = (1 - u)/(1 + u),  psi^2 = (1 + u)^2,   g_00 = -N^2 = -1 + 2U - 2U^2,   g_ij = psi^4 delta_ij = (1 + 2U) delta_ij

A moving source (velocity V, place X(t), acceleration A Newtonian, followed in time) is read as

    g_00 = -N^2 + lam U V^2,   g_0i = -k U V_i,   U = m2 (1 - c u1) / R,   1/R = (1/r)(1 - mu (n.V)^2/2),   u1 = m1/(2r)

and body 1's coordinate acceleration is the plain geodesic of that metric, a^i = -Gamma^i_ab w^a w^b + v^i Gamma^0_ab w^a w^b,
w = (1, v1), expanded to first post-Newtonian order with nothing added by hand (the source's acceleration enters only
through d_t g_0i). In the twelve-term basis of run 2132 the result is, exactly,

    a1 = -1, a2 = k, a3 = -lam/2, a4 = a5 = 0, a6 = 3 mu/2, a7 = c/2 + k, a8 = 4;  b1 = 4, b2 = -3, b3 = -k, b4 = k - mu.

What is computed here:
  - the static part from the clock and the ruler;
  - (k, lam, mu) = (4, 4, 1) from the moving source's reading (either route below);
  - the geodesic, exactly, for any (k, lam, mu, c);
  - the conditions a conserved first post-Newtonian momentum puts on the twelve coefficients (the left null space of the
    general ansatz; CRY-1803's two), and from them c = 2: the source factor 1 - 2u;
  - the conserved momentum itself.
At (k, lam, mu, c) = (4, 4, 1, 2) the law is Einstein, Infeld and Hoffmann's term by term (tests/spacetime/test_two_bodies).

PUT IN (CRY-2069), read from config:
  - 'body_reads_own_field' (False): a body does not read its own excess; GR's regularisation (Infeld; Hadamard, Blanchet
    2014) says the same at this order. Read True, the excess at the body diverges and nothing is computed.
  - 'moving_source_reading' ("boosted rest field"): a moving source's excess is its rest excess seen boosted (the
    relativity principle for the source), giving (k, lam, mu) = (4, 4, 1) by the Lorentz boost of 2U (dt^2 + dx^2) and
    the rest-frame distance. The other route, "doppler links": weights D^k of the exact Doppler factor on E12's eight
    null links (physics.observer.spacetime.net.LINKS), increasing with the arrivals, read at the retarded place; then a conserved
    momentum forces k = 4 (the other root, -2, decreases with the arrivals) and the retarded reading gives mu = 1.
  - the source factor is a number per step (u1 at the source, not differentiated in the field point): the convention
    under which the forced a7 = 5 reads as '1 - 2u' (CRY-1803).
Not here: second post-Newtonian order (psi^-2 or N for the source factor, CRY-1799); more than two bodies; the
retardation's acceleration part, which has zero gradient at the body (by hand, run 2236).
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence
from fractions import Fraction
from functools import lru_cache

import sympy as sp

from physics import config
from physics.cache import freeze
from physics.observer.spacetime import gravity, net

# the twelve coefficients of the 1PN two-body acceleration (basis of run 2132, CRY-1803)
COEFFICIENTS: tuple[str, ...] = ("a1", "a2", "a3", "a4", "a5", "a6", "a7", "a8", "b1", "b2", "b3", "b4")

m1, m2, r = sp.symbols("m1 m2 r", positive=True)
V1 = sp.Matrix(sp.symbols("v1x v1y v1z", real=True))
V2 = sp.Matrix(sp.symbols("v2x v2y v2z", real=True))
K, LAM, MU, C = sp.symbols("k lam mu c")
_s, _t = sp.symbols("s t")                      # the order counter (masses s^2, velocities s) and coordinate time
DIM = len(net.LINKS[0])                         # three directions of space


def symbols_map(mm1, mm2, rr, vv1, vv2) -> dict:
    """substitution from this module's symbols to a caller's (masses, distance, the two velocities)"""
    out = {m1: mm1, m2: mm2, r: rr}
    out.update({V1[i]: vv1[i] for i in range(DIM)})
    out.update({V2[i]: vv2[i] for i in range(DIM)})
    return out


# ---- the static part: the clock and the ruler ------------------------------------------------------------------
def clock_form(u):
    """N = (1 - u)/(1 + u): gravity.clock as a formula in u (checked against it at rational points in the tests)"""
    return (1 - u) / (1 + u)


def ruler_form(u):
    """psi^2 = (1 + u)^2: gravity.ruler as a formula in u"""
    return (1 + u) ** 2


def static_metric(U):
    """(g_00, g_ii) of the clock and the ruler at excess U = 2u, to the order the first post-Newtonian motion reads:
    g_00 = -N^2 to U^2, g_ii = psi^4 to U."""
    x = sp.Dummy("x")
    g00 = sp.expand(sp.series(-clock_form(x / 2) ** 2, x, 0, 3).removeO())
    gii = sp.expand(sp.series(ruler_form(x / 2) ** 2, x, 0, 2).removeO())
    return g00.subs(x, U), gii.subs(x, U)


# ---- the moving source's reading ---------------------------------------------------------------------------------
def boosted_rest_field() -> dict[str, sp.Expr]:
    """(k, lam, mu) of the rest excess seen boosted: the Lorentz boost (velocity V along the first axis) of the linear
    static part h = 2U diag(1, 1, 1, 1), read as h_0i = -k U V_i and h_00 = 2U + lam U V^2 to V^2; and the rest-frame
    distance of a lab-simultaneous separation r n, 1/R = (1/r)(1 - mu (n.V)^2/2) to V^2."""
    V, U, e, cth = sp.symbols("V U e cth", positive=True)
    g00, gii = static_metric(U)
    h_rest = sp.diag(sp.expand(g00 + 1).coeff(U, 1) * U, *[sp.expand(gii - 1)] * DIM)
    v = e * V
    gam = 1 / sp.sqrt(1 - v**2)
    Lam = sp.eye(DIM + 1)                        # lab -> rest frame: t' = gam (t - v x), x' = gam (x - v t)
    Lam[0, 0] = Lam[1, 1] = gam
    Lam[0, 1] = Lam[1, 0] = -gam * v
    h_lab = Lam.T * h_rest * Lam
    ser = lambda z: sp.series(z, e, 0, 3).removeO()
    k = sp.simplify(-ser(h_lab[0, 1]) / (U * v))
    lam = sp.simplify((ser(h_lab[0, 0]) - 2 * U) / (U * v**2))
    sth = sp.sqrt(1 - cth**2)                    # n = (cth, sth, 0)
    R = sp.sqrt((gam * cth) ** 2 + sth**2)       # rest-frame distance over r: x' = gam x along V
    mu = sp.simplify(-2 * (ser(1 / R) - 1) / (v * cth) ** 2)
    return {"k": k, "lam": lam, "mu": mu}


@lru_cache(maxsize=None)
def link_field(f1, f2) -> tuple[sp.Expr, sp.Expr]:
    """Weights f(D) of the exact Doppler factor D = 1/(gamma (1 - V.s)) on E12's eight null links s (net.LINKS, unit
    length), calibrated so that at rest the link sum is the static 2U (dt^2 + dx^2): h = U eta + w U sum_s f(D_s) l_s l_s,
    l_s = (-1, s) lowered, w = 1 / sum_s s_x^2. To V^2 only f(1) = 1, f1 = f'(1), f2 = f''(1) matter. Returns
    (k, lam) with h_0i = -k U V_i, h_00 = 2U + lam U V^2."""
    e = sp.Symbol("e")
    Vc = sp.Matrix([sp.Rational(DIM, 10), -sp.Rational(1, DIM + 2), sp.Rational(1, DIM + 4)])    # a generic direction
    S = [sp.Matrix(L) / sp.sqrt(sum(x * x for x in L)) for L in net.LINKS]
    w = 1 / sum(s[0] ** 2 for s in S)
    assert sum((w * s * s.T for s in S), sp.zeros(DIM, DIM)) == sp.eye(DIM)      # at rest: h_ij = 2U delta_ij
    a, b = sp.symbols("a b")                                   # V.s and V^2 of the unit-speed direction, speed e
    D = sp.series(sp.sqrt(1 - e**2 * b) / (1 - e * a), e, 0, 3).removeO()       # D = 1/(gamma (1 - e a))
    F = sp.expand(1 + f1 * (D - 1) + f2 * (D - 1) ** 2 / 2)
    F = sum(F.coeff(e, j) * e**j for j in range(3))                             # f(D) to e^2
    V2 = (Vc.T * Vc)[0]
    h00, h0 = sp.Integer(-1), sp.zeros(DIM, 1)
    for s in S:
        f = F.subs({a: (Vc.T * s)[0], b: V2})
        h00 += w * f
        h0 += -w * f * s
    h00 = sp.expand(h00)
    assert sp.simplify(h00.coeff(e, 0) - 2) == 0                                 # at rest: h_00 = 2U
    lam = sp.simplify(h00.coeff(e, 2) / V2)
    ks = {sp.simplify(-sp.expand(h0[i]).coeff(e, 1) / Vc[i]) for i in range(DIM)}
    assert len(ks) == 1
    return ks.pop(), sp.expand(lam)


def links_power_matching_the_boost() -> int:
    """The power k of D^k (f'(1) = k, f''(1) = k(k - 1)) for which the eight links carry the boosted rest field."""
    b = boosted_rest_field()
    k1, lam = link_field(K, K * (K - 1))
    sols = sp.solve([k1 - b["k"], lam - b["lam"]], K, dict=True)
    assert len(sols) == 1
    return int(sols[0][K])


def retarded_profile_mu() -> sp.Expr:
    """mu of the retarded reading (the Lienard-Wiechert identity, textbook): a source in uniform motion read where it
    was when it wrote, along the light cone, with one factor of the arrival rate D_ret: D_ret / r_ret = 1/R; to V^2
    1/R = (1/r)(1 - mu (n.V)^2/2)."""
    V, e, cth = sp.symbols("V e cth", positive=True)
    sth = sp.sqrt(1 - cth**2)
    v = e * V
    X, Y = cth, sth                                                   # field point at r = 1, source at the origin at t = 0
    tr = -(v * X + sp.sqrt(X**2 + Y**2 - v**2 * Y**2)) / (1 - v**2)  # the retarded time, t_r < 0
    rr = -tr
    nx = (X - v * tr) / rr
    D = sp.sqrt(1 - v**2) / (1 - v * nx)
    ser = sp.series(D / rr, e, 0, 3).removeO()
    return sp.simplify(-2 * (ser - 1) / (v * cth) ** 2)


def links_power_from_momentum() -> tuple[int, ...]:
    """The powers k of D^k on the eight links for which a conserved momentum exists, with mu from the retarded reading
    and the source factor free (run 2236): lam(k) = k(k - 2)/2 from the links; the conditions leave k in (-2, 4)."""
    k1, lam = link_field(K, K * (K - 1))
    sub = {K: k1, LAM: lam, MU: retarded_profile_mu()}
    fam = {nm: v.subs(sub, simultaneous=True) for nm, v in family_coefficients().items()}
    sols = sp.solve(_apply(momentum_conditions(), fam), [K, C], dict=True)
    return tuple(sorted(int(s[K]) for s in sols))


def reading() -> dict[str, sp.Expr]:
    """(k, lam, mu) of the put-in reading of a moving source ('moving_source_reading').
    ansatz: moving_source_reading"""
    how = config.get("moving_source_reading")
    if how == "boosted rest field":
        return boosted_rest_field()
    if how == "doppler links":
        k = max(links_power_from_momentum())                        # the weight grows with the arrivals
        return {"k": sp.Integer(k), "lam": link_field(k, k * (k - 1))[1], "mu": retarded_profile_mu()}
    raise ValueError(f"moving_source_reading: {how!r}")


# ---- the geodesic --------------------------------------------------------------------------------------------------
def _geodesic(n: tuple, k, lam, mu, c) -> sp.Matrix:
    """body 1's coordinate acceleration (Newton plus first post-Newtonian part) in body 2's excess, body 2 at the origin
    at t = 0, body 1 at r n (n a rational unit vector)."""
    if config.get("body_reads_own_field"):
        raise ValueError("a body reading its own excess diverges at the body: nothing to compute")
    s, t = _s, _t
    Xf = sp.Matrix(sp.symbols("X0:3", real=True))           # the field point
    A = sp.Matrix(sp.symbols("A0:3", real=True))            # the source's acceleration, a number, followed in time
    Xs = s * V2 * t + s**2 * A * t**2 / 2
    Vt = s * V2 + s**2 * A * t
    d = Xf - Xs
    rr = sp.sqrt((d.T * d)[0])
    nV = (d.T * Vt)[0] / rr
    U = s**2 * m2 * (1 - c * s**2 * m1 / (2 * r)) / rr * (1 - mu * nV**2 / 2)
    g00, gii = static_metric(U)
    g = sp.zeros(DIM + 1, DIM + 1)
    g[0, 0] = g00 + lam * U * (Vt.T * Vt)[0]
    for i in range(DIM):
        g[0, i + 1] = g[i + 1, 0] = -k * U * Vt[i]
        g[i + 1, i + 1] = gii
    coords = [t, *Xf]
    nn = sp.Matrix(n)
    sub = {t: 0}
    sub.update({Xf[i]: r * nn[i] for i in range(DIM)})
    sub.update({A[i]: m1 * nn[i] / r**2 for i in range(DIM)})       # body 2 falls toward body 1 (Newton)
    top = 4                                                          # the first post-Newtonian order: s^4
    trunc = lambda z: sp.Add(*[sp.expand(z).coeff(s, j) * s**j for j in range(top + 1)])
    G = g.subs(sub).applyfunc(trunc)
    DG = [g.diff(x).subs(sub).applyfunc(trunc) for x in coords]
    eta = sp.diag(-1, *[1] * DIM)
    h = G - eta
    Gi = (eta - eta * h * eta + eta * h * eta * h * eta).applyfunc(trunc)   # the inverse to the order read
    w = [1] + [s * V1[i] for i in range(DIM)]
    rng = range(DIM + 1)
    quad = [sum(w[a] * DG[a][dd, b] * w[b] for a in rng for b in rng)
            - sum(DG[dd][a, b] * w[a] * w[b] for a in rng for b in rng) / 2 for dd in rng]
    Gam = [sum(Gi[cc, dd] * quad[dd] for dd in rng) for cc in rng]
    acc = []
    for i in range(DIM):
        ser = sp.expand(-Gam[i + 1] + s * V1[i] * Gam[0])
        acc.append(ser.coeff(s, 2) + ser.coeff(s, 4))
    return sp.Matrix(acc)


def acceleration(n=(0, 0, 1), k=None, lam=None, mu=None, c=None) -> sp.Matrix:
    """Body 1's coordinate acceleration to first post-Newtonian order, masses (m1, m2), distance r and velocities
    (V1, V2) as symbols, n = (x1 - x2)/r a rational unit vector. Unset parameters take the put-in reading (k, lam, mu)
    and the source factor forced by a conserved momentum.
    ansatz: body_reads_own_field; ansatz: moving_source_reading"""
    rd = reading()
    k = rd["k"] if k is None else k
    lam = rd["lam"] if lam is None else lam
    mu = rd["mu"] if mu is None else mu
    c = forced_source_factor() if c is None else c
    n = tuple(sp.nsimplify(x) for x in n)
    assert sum(x * x for x in n) == 1
    return _geodesic(n, k, lam, mu, c)


def _basis(n: sp.Matrix, coef: dict) -> sp.Matrix:
    """the twelve-term 1PN acceleration of run 2132, beyond Newton, with coefficients `coef`"""
    d = lambda a, b: (a.T * b)[0]
    sc = (coef["a1"] * d(V1, V1) + coef["a2"] * d(V1, V2) + coef["a3"] * d(V2, V2) + coef["a4"] * d(n, V1) ** 2
          + coef["a5"] * d(n, V1) * d(n, V2) + coef["a6"] * d(n, V2) ** 2 + coef["a7"] * m1 / r + coef["a8"] * m2 / r)
    return (m2 / r**2) * (n * sc + V1 * (coef["b1"] * d(n, V1) + coef["b2"] * d(n, V2))
                          + V2 * (coef["b3"] * d(n, V1) + coef["b4"] * d(n, V2)))


def _read_coefficients(acc: sp.Matrix, n: sp.Matrix) -> dict[str, sp.Expr]:
    """the twelve coefficients of an acceleration, by matching every monomial in masses and velocities (exact; a
    residual outside the basis raises)"""
    X = dict(zip(COEFFICIENTS, sp.symbols("X_a1:9 X_b1:5")))
    resid = (acc + m2 * n / r**2 - _basis(n, X)).applyfunc(lambda z: sp.expand(z * r**3))
    gens = [m1, m2, r, *V1, *V2]
    eqs = [cf for z in resid for cf in sp.Poly(z, *gens).coeffs()]
    sol = sp.solve(eqs, list(X.values()), dict=True)
    assert len(sol) == 1 and set(sol[0]) == set(X.values()), "the acceleration is not in the twelve-term basis"
    return {name: sp.factor(sol[0][X[name]]) for name in COEFFICIENTS}


@lru_cache(maxsize=None)
def family_coefficients() -> Mapping[str, sp.Expr]:
    """the twelve coefficients of the plain geodesic as polynomials in (k, lam, mu, c) (CRY-2066)
    ansatz: body_reads_own_field"""
    n = sp.Matrix([0, 0, 1])
    return freeze(_read_coefficients(_geodesic((0, 0, 1), K, LAM, MU, C), n))


def coefficients() -> dict[str, sp.Expr]:
    """the twelve coefficients at the put-in reading and the forced source factor"""
    rd = reading()
    sub = {K: rd["k"], LAM: rd["lam"], MU: rd["mu"], C: forced_source_factor()}
    return {name: sp.nsimplify(v.subs(sub)) for name, v in family_coefficients().items()}


# ---- a conserved momentum ------------------------------------------------------------------------------------------
def _apply(conds: Sequence[sp.Expr], coef: dict[str, sp.Expr]) -> list[sp.Expr]:
    """conditions written in the coefficient symbols, evaluated at `coef`"""
    A = dict(zip(COEFFICIENTS, sp.symbols(" ".join(COEFFICIENTS))))
    return [sp.expand(c.subs({A[nm]: coef[nm] for nm in COEFFICIENTS})) for c in conds]


def _momentum_ansatz():
    """the most general 1PN correction to m1 v1 + m2 v2 built from the two masses, n, v1, v2 and r: each mass times a
    vector (v1, v2 or n) times a scalar that makes it of the order m v^3; and each pair of masses over r times v1, v2,
    n (n.v1), n (n.v2). Returns (x, |x|, n, P as a function of the relative place x, unknowns, the unknowns of the
    terms that come apart when the bodies are far apart: m_i v_i v_i^2 and m1 m2/r times the four)."""
    x = sp.Matrix(sp.symbols("x0:3", real=True))
    rr = sp.sqrt((x.T * x)[0])
    n = x / rr
    d = lambda a, b: (a.T * b)[0]
    quad = [d(V1, V1), d(V1, V2), d(V2, V2), d(n, V1) ** 2, d(n, V1) * d(n, V2), d(n, V2) ** 2]
    lin = [d(n, V1), d(n, V2)]
    cubic = [l * q for l in lin for q in quad[:3]] + [d(n, V1) ** a * d(n, V2) ** (DIM - a) for a in range(DIM + 1)]
    terms, apart = [], []
    for M, own in ((m1, V1), (m2, V2)):
        for V in (V1, V2):
            for q in quad:
                apart.append(V == own and q == d(own, own))
                terms.append(M * V * q)
        terms += [M * n * cu for cu in cubic]
        apart += [False] * len(cubic)
    for MM in (m1 * m1, m1 * m2, m2 * m2):
        new = [MM / rr * V for V in (V1, V2)] + [MM / rr * n * l for l in lin]
        terms += new
        apart += [MM == m1 * m2] * len(new)
    p = sp.symbols(f"p0:{len(terms)}")
    P = m1 * V1 + m2 * V2 + sum((pi * T for pi, T in zip(p, terms)), sp.zeros(DIM, 1))
    return x, rr, n, P, list(p), [pi for pi, a in zip(p, apart) if a]


@lru_cache(maxsize=None)
def _momentum_system():
    """(equations, unknowns, x, P, separable unknowns): dP/dt = 0 at first post-Newtonian order for the accelerations with
    the twelve coefficients as symbols a1..b4, body 2's the image of body 1's under the exchange; the equations are
    linear in the ansatz's unknowns and in the coefficients"""
    coef = dict(zip(COEFFICIENTS, sp.symbols(" ".join(COEFFICIENTS))))
    x, rr, n, P, p, apart = _momentum_ansatz()
    sv = {m1: _s**2 * m1, m2: _s**2 * m2}
    sv.update({V1[i]: _s * V1[i] for i in range(DIM)})
    sv.update({V2[i]: _s * V2[i] for i in range(DIM)})
    swap = {m1: m2, m2: m1}
    swap.update({V1[i]: V2[i] for i in range(DIM)})
    swap.update({V2[i]: V1[i] for i in range(DIM)})
    a1 = -m2 * n / rr**2 + _basis(n, coef).subs(r, rr)
    a2 = a1.subs({**swap, **{x[i]: -x[i] for i in range(DIM)}}, simultaneous=True)
    dP = sp.zeros(DIM, 1)
    for j in range(DIM):
        dP += P.diff(x[j]) * (V1[j] - V2[j]) + P.diff(V1[j]) * a1[j] + P.diff(V2[j]) * a2[j]
    at = {x[0]: 0, x[1]: 0, x[2]: 1}                     # n along the third axis, r = 1 (the order fixes the power of r)
    eqs = []
    for z in dP:
        z = sp.expand(z.subs(at).subs(sv, simultaneous=True)).coeff(_s, 6)     # m^2 v^3: the first post-Newtonian order
        eqs += sp.Poly(z, m1, m2, *V1, *V2).coeffs()
    return freeze((tuple(eqs), tuple(p), x, P, tuple(apart)))


@lru_cache(maxsize=None)
def momentum_conditions() -> tuple[sp.Expr, ...]:
    """The conditions a conserved first post-Newtonian momentum puts on the twelve coefficients (written in symbols
    a1..b4): the left null space of the ansatz's equations applied to their right-hand side."""
    A = dict(zip(COEFFICIENTS, sp.symbols(" ".join(COEFFICIENTS))))
    eqs, p, _, _, _ = _momentum_system()
    M, b = sp.linear_eq_to_matrix(list(eqs), list(p))
    out = []
    for y in M.T.nullspace():
        cond = sp.expand((y.T * b)[0])
        if cond != 0:
            out.append(cond)
    basis = sp.Matrix([[sp.expand(cd).coeff(A[k]) for k in COEFFICIENTS] for cd in out])
    rows = basis.rref()[0]
    sy = sp.Matrix([A[k] for k in COEFFICIENTS])
    return tuple(sp.expand((rows.row(i) * sy)[0]) for i in range(rows.rank()))


@lru_cache(maxsize=None)
def forced_source_factor() -> sp.Expr:
    """c in U = m2 (1 - c m1/(2r))/R for which a conserved first post-Newtonian momentum exists, at the put-in reading
    (k, lam, mu): unique.
    ansatz: moving_source_reading"""
    rd = reading()
    fam = {nm: v.subs({K: rd["k"], LAM: rd["lam"], MU: rd["mu"]}) for nm, v in family_coefficients().items()}
    sols = sp.solve(_apply(momentum_conditions(), fam), C, dict=True)
    assert len(sols) == 1, sols
    return sols[0][C]


def source_factor(M: Fraction, rho: Fraction) -> Fraction:
    """the source's strength factor 1 - c u at the forced c, u = gravity.u_of(M, rho) the other body's excess there"""
    return 1 - Fraction(int(forced_source_factor())) * gravity.u_of(M, rho)


def conserved_momentum(n=(0, 0, 1)) -> sp.Matrix:
    """The momentum conserved at first post-Newtonian order under the package's two-body law, at relative direction n
    (rational, unit), masses, r and velocities as symbols: unique among the momenta that come apart into the two bodies'
    own when they are far apart (each body's m v (1 + v^2/2 ...) its own; the general ansatz leaves one more: the
    Newtonian momentum times the relative Newtonian energy per reduced mass, conserved at this order and not separable)."""
    eqs, p, x, P, apart = _momentum_system()
    keep = set(apart)
    zero = {q: 0 for q in p if q not in keep}
    eqs = _apply([e.subs(zero) for e in eqs], coefficients())
    sol = sp.solve(eqs, sorted(keep, key=str), dict=True)
    assert len(sol) == 1 and set(sol[0]) == keep, "the conserved momentum is not unique among the separable ones"
    nn = [sp.nsimplify(z) for z in n]
    return P.subs(zero).subs(sol[0]).subs({x[i]: r * nn[i] for i in range(DIM)}).applyfunc(sp.expand)
