"""Run 1322: every way to make a tick from the three thirds of the body's move, and the law each gives.

One hand's move at momentum p is a unit quaternion. A tick with its thirds in order s (a string over
'xyz') is w_s(p) = q_s0 q_s1 q_s2 (operator product, as DiracWalk.weyl = qx qy qz). The other hand gets
the conjugate of each tick's move. A pattern is a list of tick orders, tick 1 first; its T-tick product is
W = w_T ... w_1 (hand 1) and conj(w_T) ... conj(w_1) (hand 2).

Exact part: sympy series of 1 - Re W in a small momentum (truncated polynomials), turned into E^2 a tick.
Numerical part: zeros of the massless E per zone of the body-centred net; evenness under p -> -p; with a
flip angle, whether U_T + U_T^-1 is a scalar (one band); the field's thirds (TickAsGraph) commute.
No random numbers inside the model; random momenta for spot checks with seed 1322.
"""
import itertools, json, math
import numpy as np
import sympy as sp

rng = np.random.default_rng(1322)
EVEN = {"xyz", "yzx", "zxy"}
ODD = {"zyx", "yxz", "xzy"}
AX = {"x": 0, "y": 1, "z": 2}

# ---------------------------------------------------------------- exact series
e, x, y, z = sp.symbols("e x y z")
ORD = 6  # keep terms up to e^ORD


def trunc(a):
    a = sp.expand(a)
    return sum(a.coeff(e, n) * e**n for n in range(ORD + 1))


def cs(t):
    c = 1 - (e * t) ** 2 / 2 + (e * t) ** 4 / 24 - (e * t) ** 6 / 720
    s = e * t - (e * t) ** 3 / 6 + (e * t) ** 5 / 120
    return c, s


def qmul(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return tuple(trunc(v) for v in (
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0))


def qconj(a):
    return (a[0], -a[1], -a[2], -a[3])


cx, sx = cs(x); cy, sy = cs(y); cz, sz = cs(z)
QS = {"x": (cx, -sx, 0, 0), "y": (cy, 0, -sy, 0), "z": (cz, 0, 0, -sz)}
_wcache = {}


def wsym(order):
    if order not in _wcache:
        q = QS[order[0]]
        for c in order[1:]:
            q = qmul(q, QS[c])
        _wcache[order] = q
    return _wcache[order]


def Wsym(pattern, hand):
    W = (1, 0, 0, 0)
    for o in pattern:
        w = wsym(o) if hand == 1 else qconj(wsym(o))
        W = qmul(w, W)
    return W


def E2_series(pattern, hand):
    T = len(pattern)
    d = trunc(1 - Wsym(pattern, hand)[0])
    # (arccos(1-d))^2 = 2d + d^2/3 + 8 d^3/45 + ...; d = O(e^2), so d^3 = O(e^6): keep it
    E2 = trunc(2 * d + d**2 / 3 + sp.Rational(8, 45) * d**3) / T**2
    E2 = sp.expand(E2)
    return {n: sp.factor(E2.coeff(e, n)) for n in range(2, ORD + 1)}


# ---------------------------------------------------------------- numerics
def qnum(ax, p):  # p shape (...,3)
    t = p[..., ax]
    out = np.zeros(p.shape[:-1] + (4,))
    out[..., 0] = np.cos(t)
    out[..., 1 + ax] = -np.sin(t)
    return out


def qmul_n(a, b):
    a0, a1, a2, a3 = np.moveaxis(a, -1, 0)
    b0, b1, b2, b3 = np.moveaxis(b, -1, 0)
    return np.stack([a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
                     a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
                     a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
                     a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0], -1)


def qconj_n(a):
    return a * np.array([1, -1, -1, -1])


def w_n(order, p):
    q = qnum(AX[order[0]], p)
    for c in order[1:]:
        q = qmul_n(q, qnum(AX[c], p))
    return q


def W_n(pattern, p, hand):
    W = np.zeros(p.shape[:-1] + (4,)); W[..., 0] = 1
    for o in pattern:
        w = w_n(o, p) if hand == 1 else qconj_n(w_n(o, p))
        W = qmul_n(w, W)
    return W


def L(q):  # quaternion -> 2x2 complex, i->i s3, j->i s2, k->i s1 (a homomorphism)
    a, b, c, d = q
    return np.array([[a + 1j * b, c + 1j * d], [-c + 1j * d, a - 1j * b]])


def step4(a, q):
    ca, sa = math.cos(a), math.sin(a)
    Lw, Lb = L(q), L(qconj_n(np.array(q)))
    return np.block([[ca * Lw, -sa * Lb], [sa * Lw, ca * Lb]])


def period_matrix(pattern, angles, p):
    """angles: list of flip angles, cycled; the full period is lcm(len(pattern), len(angles))."""
    T = len(pattern) * len(angles) // math.gcd(len(pattern), len(angles))
    M = np.eye(4, dtype=complex)
    for t in range(T):
        M = step4(angles[t % len(angles)], w_n(pattern[t % len(pattern)], p)) @ M
    return M, T


def one_band(pattern, angles, n=12):
    worst = 0.0
    for _ in range(n):
        p = rng.uniform(-np.pi, np.pi, 3)
        M, T = period_matrix(pattern, angles, p)
        S = M + M.conj().T
        worst = max(worst, np.abs(S - np.trace(S) / 4 * np.eye(4)).max())
    return worst


def zone_key(p, tol=1e-4):
    # zone of the body-centred net: [0,2pi)^3 modulo pi*(a,b,c) with a+b+c even
    k = np.floor(p / np.pi + 1e-9)
    q = p - k * np.pi
    q = np.where(q > np.pi - 1e-6, 0.0, q)
    par = int(k.sum()) % 2
    return tuple(np.round(q / tol).astype(int)) + (par,)


def zeros(pattern, hand, target, N=48):
    """Points of the zone where W = target (+1: E = 0; -1: T E = pi), massless, one hand."""
    from scipy.optimize import minimize
    g = np.arange(N) * 2 * np.pi / N
    P = np.stack(np.meshgrid(g, g, g, indexing="ij"), -1)
    f = 1 - target * W_n(pattern, P, hand)[..., 0]
    near = f < 0.02
    nnear = int(near.sum())
    found = {}
    # local minima on the periodic grid
    lm = near.copy()
    for ax in range(3):
        for sh in (1, -1):
            lm &= f <= np.roll(f, sh, axis=ax)
    cand = list(zip(*np.nonzero(lm)))
    if len(cand) > 300:  # zeros that are not isolated points (lines or surfaces): do not minimise each
        return -1, ["not isolated: %d grid minima" % len(cand)], nnear / N**3
    for idx in cand:
        p0 = P[idx]
        r = minimize(lambda pp: 1 - target * W_n(pattern, pp[None, :], hand)[0, 0], p0,
                     method="Nelder-Mead", options={"xatol": 1e-10, "fatol": 1e-14, "maxiter": 4000})
        if r.fun < 1e-9:
            pp = np.mod(r.x, 2 * np.pi)
            found[zone_key(pp)] = [round(v / np.pi, 4) for v in pp]
    frac = nnear / N**3
    return len(found), sorted(found.values()), frac


def even_in_p(pattern, hand, n=20):
    worst = 0.0
    for _ in range(n):
        p = rng.uniform(-np.pi, np.pi, 3)
        a = W_n(pattern, p[None], hand)[0, 0]
        b = W_n(pattern, -p[None], hand)[0, 0]
        worst = max(worst, abs(a - b))
    return worst


def chirality(pattern, hand, p0, h=1e-6):
    """Sign of det of the linear map delta -> vector part of W(p0+delta) (W(p0)=1): the hand of a zero."""
    J = np.zeros((3, 3))
    for i in range(3):
        d = np.zeros(3); d[i] = h
        J[:, i] = (W_n(pattern, (p0 + d)[None], hand)[0, 1:] - W_n(pattern, (p0 - d)[None], hand)[0, 1:]) / (2 * h)
    return int(np.sign(np.linalg.det(J))), float(np.linalg.det(J))


# ---------------------------------------------------------------- the field's thirds
def field_thirds():
    links = list(itertools.product([0, 1], repeat=3))
    idx = {s: i for i, s in enumerate(links)}

    def sgn(a, b):
        return -1 if (a and b) else 1

    def R(k):
        M = np.zeros((8, 8))
        for s in links:
            for t in links:
                if all(s[j] == t[j] for j in range(3) if j != k):
                    M[idx[s], idx[t]] = sgn(s[k], t[k])
        return M

    def G(k, a, b):
        M = np.zeros((8, 8), dtype=complex)
        for t in links:
            s = list(t); s[k] = 1 - t[k]
            M[idx[tuple(s)], idx[t]] = b if t[k] else a
        return M

    out = {}
    worst = 0.0
    for _ in range(5):
        a = np.exp(1j * rng.uniform(0, 6.3, 3)); b = np.exp(1j * rng.uniform(0, 6.3, 3))
        T = [G(k, a[k], b[k]) @ R(k) for k in range(3)]
        for i, j in [(0, 1), (0, 2), (1, 2)]:
            worst = max(worst, np.abs(T[i] @ T[j] - T[j] @ T[i]).max())
        # all six orders of the three thirds give one product
        prods = [T[o[0]] @ T[o[1]] @ T[o[2]] for o in itertools.permutations(range(3))]
        worst = max(worst, max(np.abs(P - prods[0]).max() for P in prods))
    out["field_thirds_commute_max_commutator"] = worst
    # the walk's thirds: one 2x2 spin for three axes
    p = np.array([0.4, 0.3, 0.2])
    A = [L(qnum(k, p[None])[0]) for k in range(3)]
    out["walk_thirds_commutator_xy_at_(0.4,0.3,0.2)"] = float(np.abs(A[0] @ A[1] - A[1] @ A[0]).max())
    return out


# ---------------------------------------------------------------- patterns
patterns = {}
for o in ["xyz", "yzx", "zxy", "zyx", "yxz", "xzy"]:
    patterns["fixed " + o] = [o]
for a_ in ["xyz", "yzx", "zxy"]:
    for b_ in ["zyx", "yxz", "xzy"]:
        patterns[f"alt {a_}/{b_}"] = [a_, b_]
patterns["alt xyz/yzx (both even)"] = ["xyz", "yzx"]
patterns["alt zyx/xzy (both odd)"] = ["zyx", "xzy"]
patterns["screw of orders xyz,yzx,zxy"] = ["xyz", "yzx", "zxy"]
patterns["screw of orders zyx,yxz,xzy"] = ["zyx", "yxz", "xzy"]
patterns["palindrome of palindromes xyz,zyx,zyx,xyz"] = ["xyz", "zyx", "zyx", "xyz"]
patterns["all six, lexicographic"] = ["xyz", "xzy", "yxz", "yzx", "zxy", "zyx"]
patterns["all six, adjacent swaps (SJT)"] = ["xyz", "xzy", "zxy", "zyx", "yzx", "yxz"]
patterns["all six, each cyclic order then its reverse"] = ["xyz", "zyx", "yzx", "xzy", "zxy", "yxz"]

Q4 = x**2 * y**2 + x**2 * z**2 + y**2 * z**2
k2 = x**2 + y**2 + z**2

results = {"patterns": {}}
for name, pat in patterns.items():
    rec = {"ticks": pat, "period": len(pat)}
    for hand in (1, 2):
        ser = E2_series(pat, hand)
        first = None
        for n in range(3, ORD + 1):
            if sp.simplify(ser[n]) != 0:
                first = (n, ser[n]); break
        nz0, z0, frac0 = zeros(pat, hand, +1)
        nzpi, zpi, fracpi = zeros(pat, hand, -1)
        chis = [chirality(pat, hand, np.array(v) * np.pi)[0] for v in z0] if nz0 > 0 else []
        rec[f"hand{hand}"] = {
            "E2_order2": str(sp.simplify(ser[2])),
            "E2_order3": str(ser[3]),
            "E2_order4": str(ser[4]),
            "E2_order4_over_field_Q4": str(sp.simplify(ser[4] + 0 * Q4)),
            "first_departure": f"order {first[0]}: {first[1]}" if first else "none up to order 6",
            "zeros_E0_per_zone": nz0, "zeros_E0": z0, "grid_share_near_E0": frac0,
            "hands_of_E0_zeros": chis,
            "zeros_TEpi_per_zone": nzpi, "grid_share_near_pi": fracpi,
            "odd_part_max": even_in_p(pat, hand),
        }
    rec["one_band_theta0_mu0.3_max_offscalar"] = one_band(pat, [0.3])
    rec["one_band_mu0.3_theta0.2_alternating_max_offscalar"] = one_band(pat, [0.5, 0.1])
    results["patterns"][name] = rec
    h1 = rec["hand1"]
    print(f"{name:45s} T={len(pat)} E2: o2={h1['E2_order2']}, o3={h1['E2_order3']}, first={h1['first_departure'][:60]}"
          f" | zeros0 h1/h2={h1['zeros_E0_per_zone']}/{rec['hand2']['zeros_E0_per_zone']} "
          f"pi={h1['zeros_TEpi_per_zone']} | odd={h1['odd_part_max']:.2e} | band0={rec['one_band_theta0_mu0.3_max_offscalar']:.1e}"
          f" bandθ={rec['one_band_mu0.3_theta0.2_alternating_max_offscalar']:.1e}", flush=True)

# palindrome with theta: all period-4 pairings of orders {xyz,zyx} with flips {mu+theta, mu-theta}
pair_scan = []
mu, th = 0.3, 0.2
for ords in itertools.product(["xyz", "zyx"], repeat=4):
    for fl in itertools.product([+1, -1], repeat=4):
        if sum(fl) != 0 or ords.count("xyz") != 2:
            continue
        angles = [mu + s * th for s in fl]
        worst = 0.0
        for _ in range(6):
            p = rng.uniform(-np.pi, np.pi, 3)
            M = np.eye(4, dtype=complex)
            for t in range(4):
                M = step4(angles[t], w_n(ords[t], p)) @ M
            S = M + M.conj().T
            worst = max(worst, np.abs(S - np.trace(S) / 4 * np.eye(4)).max())
        pair_scan.append({"orders": ords, "flips": fl, "max_offscalar": worst})
results["palindrome_theta_period4_scan"] = pair_scan
ok = [r for r in pair_scan if r["max_offscalar"] < 1e-9]
print("period-4 pairings with one band at theta=0.2:", len(ok), "of", len(pair_scan))
for r in ok:
    print("   ", r["orders"], r["flips"])

# one-shot and mean
p = np.array([0.4, 0.3, 0.2])
w1, w2 = w_n("xyz", p[None])[0], w_n("zyx", p[None])[0]
mean = (w1 + w2) / 2
results["mean_of_two_orders_normSq_at_(0.4,0.3,0.2)"] = float((mean**2).sum())
results["field_thirds"] = field_thirds()
print(json.dumps(results["field_thirds"]), results["mean_of_two_orders_normSq_at_(0.4,0.3,0.2)"])


def default(o):
    if isinstance(o, (np.integer,)):
        return int(o)
    if isinstance(o, (np.floating,)):
        return float(o)
    if isinstance(o, tuple):
        return list(o)
    return str(o)


json.dump(results, open(__file__.replace("run.py", "results.json"), "w"), indent=1, default=default)
