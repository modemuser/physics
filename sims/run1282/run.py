"""Run 1282: handed matter on the slab, the tower's runs 600 to 605 redone (one round).

numpy only. No random numbers. Exact facts are in Mixed/Particles/HandedSlab.lean; this run
discovers and checks them on grids, and does the parts that are numerical only.
"""
import json
import numpy as np

pi = np.pi
out = {}

# ---------------------------------------------------------------- (a) massless points
# The map's body move (DiracWalk.weyl): w = qx(p0) qy(p1) qz(p2), qx(p) = cos p - sin p i, ...
def qmul(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (a0*b0 - a1*b1 - a2*b2 - a3*b3,
            a0*b1 + a1*b0 + a2*b3 - a3*b2,
            a0*b2 - a1*b3 + a2*b0 + a3*b1,
            a0*b3 + a1*b2 - a2*b1 + a3*b0)

def qx(p): z = np.zeros_like(p); return (np.cos(p), -np.sin(p), z, z)
def qy(p): z = np.zeros_like(p); return (np.cos(p), z, -np.sin(p), z)
def qz(p): z = np.zeros_like(p); return (np.cos(p), z, z, -np.sin(p))

def weyl(k0, k1, k2): return qmul(qmul(qx(k0), qy(k1)), qz(k2))
def mirror(k0, k1, k2): return qmul(qmul(qz(k2), qy(k1)), qx(k0))

N = 48  # grid step pi/24 contains every quarter-turn point
g = -pi + 2*pi*np.arange(N)/N
K0, K1, K2 = np.meshgrid(g, g, g, indexing="ij")

def fcc_class(n):
    """n: integer triple in units of 2pi/N. Reduce modulo the body-centred net's reciprocal net
    (shifts by (pi,pi,0) and its turns, and 2pi). Returns a canonical representative."""
    h = N // 2  # pi
    best = None
    for s in [(0, 0, 0), (h, h, 0), (h, 0, h), (0, h, h)]:
        m = tuple((n[i] + s[i]) % N for i in range(3))
        best = m if best is None or m < best else best
    return best

def closings(u, tol=1e-12):
    res = {}
    for sign, name in [(1, "0"), (-1, "pi")]:
        idx = np.argwhere(np.abs(u - sign) < tol)
        cls = sorted({fcc_class(tuple(int(v) for v in i)) for i in idx})
        res[name] = {"cube_points": int(len(idx)),
                     "zone_classes": [[round(float(-pi + 2*pi*c/N)/pi, 4) for c in cl] for cl in cls]}
    return res

w = weyl(K0, K1, K2)
u = w[0]
out["a_weyl"] = closings(u)
# how close does |u| come to 1 away from the quarter points? (a check that the grid has no others)
far = np.ones_like(u, bool)
for sgn in (1, -1):
    for i in np.argwhere(np.abs(u - sgn) < 1e-12):
        sl = tuple(slice(max(0, i[d]-2), i[d]+3) for d in range(3))
        far[sl] = False
out["a_min_gap_far_from_points"] = float(np.min(1 - np.abs(u[far])))

def hand(point, sign):
    """Chirality: near the point w = sign*(1 - sum_j h_j(delta) e_j); hand = sign det dh/ddelta."""
    eps = 1e-6
    J = np.zeros((3, 3))
    for j in range(3):
        d = np.zeros(3); d[j] = eps
        wp = weyl(*(np.array(point) + d)); wm = weyl(*(np.array(point) - d))
        vp = -sign*np.array(wp[1:]); vm = -sign*np.array(wm[1:])
        J[:, j] = (vp - vm)/(2*eps)
    return int(np.sign(np.linalg.det(J))), float(np.linalg.det(J))

pts = {"0": [(0, 0, 0), (pi/2, pi/2, pi/2)], "pi": [(pi, 0, 0), (-pi/2, -pi/2, -pi/2)]}
out["a_hands"] = {e: {str([round(x/pi, 3) for x in p]): hand(p, 1 if e == "0" else -1) for p in ps}
                  for e, ps in pts.items()}
# the doubler's law is the mirror body's law (BOD-043): check on the grid
d = weyl(K0 + pi/2, K1 + pi/2, K2 + pi/2)
out["a_doubler_re_minus_mirror_re"] = float(np.max(np.abs(d[0] - mirror(K0, K1, K2)[0])))
out["a_doubler_is_reflected_particle"] = float(max(np.max(np.abs(d[i] - weyl(K0, -K1, K2)[i])) for i in range(4)))

# ---------------------------------------------------------------- (b) binding on the slab
def bound(m0, W, L=20000, hand="left"):
    """Solve psi(s+1) = (1 - M_eff(s)) psi(s), M = -m0 for s<0, +m0 for s>=0, psi(0)=1.
    Right hand: the transfer read the other way, psi(s) = (1 - M_eff(s)) psi(s+1).
    Bound: |psi| at both ends below 1e-6 of psi(0)."""
    A, B = 1 - m0 - W, 1 + m0 - W
    if hand == "left":
        up = abs(A)**L
        down = np.inf if B == 0 else abs(1/B)**L
    else:
        up = np.inf if A == 0 else abs(1/A)**L
        down = abs(B)**L
    return bool(up < 1e-6 and down < 1e-6)

def criterion(m0, W):
    return abs(W) < m0 < 2 - W

ms = np.round(np.arange(0.05, 2.5, 0.05), 3)
Ws = [0, 0.25, 0.5, 0.75, 1.0, 1.5, 2, 4, 6]
agree = 0; total = 0; table = {}
for W in Ws:
    rng = [float(m) for m in ms if bound(m, W)]
    table[str(W)] = [min(rng), max(rng)] if rng else []
    for m in ms:
        # skip the edges where the run's finite L blurs a strict inequality
        if min(abs(m - abs(W)), abs(m - (2 - W))) < 0.06:
            continue
        total += 1; agree += bound(m, W) == criterion(m, W)
out["b_left_binds_m0_range"] = table
out["b_criterion_agrees"] = [agree, total]
out["b_right_binds_any_m0_pos"] = {str(W): any(bound(m, W, hand="right") for m in ms) for W in Ws}
out["b_right_binds_on_antiwall_W0"] = [float(m) for m in -ms if bound(m, 0, hand="right")][:3]
def criterionR(m0, W):
    return abs(2 - W) < m0 < W
agR = totR = 0
for W in Ws:
    for m in ms:
        if min(abs(m - abs(2 - W)), abs(m - W)) < 0.06:
            continue
        totR += 1; agR += bound(m, W, hand="right") == criterionR(m, W)
out["b_right_criterion_agrees"] = [agR, totR]

# the same as zero modes of an operator: D_L psi(s) = psi(s+1) - (1 - M_eff(s)) psi(s) on a ring of
# Ls storeys with a wall at 0 (M from -m0 to +m0) and the anti-wall at Ls/2; the right hand is the
# kernel of D_L^dagger. Count singular values below 1e-4 and say where each zero mode sits.
def zero_modes(m0, W, Ls=80):
    Mv = np.where(np.arange(Ls) < Ls//2, m0, -m0) + W
    D = np.zeros((Ls, Ls))
    for s in range(Ls):
        D[s, (s + 1) % Ls] += 1; D[s, s] -= 1 - Mv[s]
    U_, sv, Vt = np.linalg.svd(D)
    res = []
    for i in np.where(sv < 1e-4)[0]:
        left = Vt[i]; right = U_[:, i]
        res.append({"left_mode_at": int(np.argmax(np.abs(left))), "right_mode_at": int(np.argmax(np.abs(right)))})
    return {"count": len(res), "modes": res, "smallest_sv": [float(x) for x in np.sort(sv)[:3]]}
out["b_zero_modes_ring"] = {f"m0={m0},W={W}": zero_modes(m0, W)
                            for m0 in (0.5, 1.5) for W in (0, 1, 2, 4)}

# ---------------------------------------------------------------- (c) the mismatch share
H = np.array([(a, b, c) for a in (1, -1) for b in (1, -1) for c in (1, -1)])
def d_formula(k): return (1 - np.prod(np.cos(k)))/2
def d_sin2(k): return float(np.mean(np.sin(H @ k / 2)**2))
def d_bits(k, phi=0.3, R=24):
    """Whole bits: b(x) = [cos(k.x + phi) >= 0] on the body-centred sites of a box (all three
    coordinates of one parity); share of the eight neighbours whose bit differs, averaged."""
    r = np.arange(-R, R)
    X = np.array(np.meshgrid(r, r, r, indexing="ij")).reshape(3, -1).T
    X = X[(X[:, 0] % 2 == X[:, 1] % 2) & (X[:, 1] % 2 == X[:, 2] % 2)]
    b0 = np.cos(X @ k + phi) >= 0
    dis = [(np.cos((X + h) @ k + phi) >= 0) != b0 for h in H]
    return float(np.mean(dis))
ks = {"0": [0, 0, 0], "(pi/2)^3": [pi/2]*3, "(pi,0,0)": [pi, 0, 0], "(-pi/2)^3": [-pi/2]*3,
      "(pi/3,0,0)": [pi/3, 0, 0], "(0.4,0.7,1.1)": [0.4, 0.7, 1.1], "(pi/4,pi/4,0)": [pi/4, pi/4, 0]}
out["c_mismatch"] = {n: {"formula": round(float(d_formula(np.array(k))), 6),
                         "mean_sin2": round(d_sin2(np.array(k)), 6),
                         "whole_bits": round(d_bits(np.array(k, float)), 4)} for n, k in ks.items()}

# ---------------------------------------------------------------- (d) 603 and 604, one round
p = mirror(K0, K1, K2)
out["d603_UplusUminus"] = closings(qmul(w, p)[0], tol=1e-12)
out["d603_UplusUplus"] = closings(qmul(w, w)[0], tol=1e-12)
for name, uu in [("Uplus", u), ("UplusUminus", qmul(w, p)[0]), ("UplusUplus", qmul(w, w)[0])]:
    out[f"d603_near_closing_share_{name}"] = {
        "0": float(np.mean(1 - uu < 1e-3)), "pi": float(np.mean(1 + uu < 1e-3))}

def su2(q):
    a, b, c, dd = q  # quaternion a + b i + c j + d k  ->  a 1 - i(b sx + c sy + d sz)
    return np.array([[a - 1j*dd, -1j*b - c], [-1j*b + c, a + 1j*dd]])

def walk604(k, th):
    UL = su2(weyl(*k)); UR = UL.conj().T  # second hand: the conjugate, as DiracWalk.step
    U0 = np.block([[UL, np.zeros((2, 2))], [np.zeros((2, 2)), UR]])
    C = np.kron(np.array([[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]]), np.eye(2))
    V = np.eye(4, dtype=complex)
    for h in [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]:
        S = np.diag([np.exp(1j*np.dot(k, h))]*2 + [1, 1])
        V = V @ (C @ S @ C.conj().T @ S.conj().T)
    return V @ U0

M = 32
gm = -pi + 2*pi*np.arange(M)/M
res604 = {}
for th in [0, pi/8, pi/4, pi/2]:
    n0 = npi = 0; gap = []
    for a in gm:
        for b in gm:
            for c in gm:
                ev = np.linalg.eigvals(walk604(np.array([a, b, c]), th))
                E = np.angle(ev)
                gap.append(np.min(np.abs(E))); n0 += np.min(np.abs(E)) < 0.05
                npi += np.min(np.abs(np.abs(E) - pi)) < 0.05
    res604[f"theta={th/pi:.3f}pi"] = {"cube_points_within_0.05_of_0": int(n0),
                                      "cube_points_within_0.05_of_pi": int(npi)}
out["d604_mixer"] = res604

# ---------------------------------------------------------------- (e) the map's line walk, turn flipped on a stretch
def coin(t): return np.array([[np.cos(t), -1j*np.sin(t)], [-1j*np.sin(t), np.cos(t)]])

def line_step(theta):
    n = len(theta); U = np.zeros((2*n, 2*n), complex)
    for x in range(n):
        xm, xp = (x - 1) % n, (x + 1) % n
        cm, cp = coin(theta[xm]), coin(theta[xp])
        U[2*x, 2*xm:2*xm+2] = cm[0]      # A'(x) = (coin(x-1) psi(x-1))_0
        U[2*x+1, 2*xp:2*xp+2] = cp[1]    # B'(x) = (coin(x+1) psi(x+1))_1
    return U

Nl, th = 240, 0.4
S = np.zeros(Nl, bool); S[60:180] = True
res_e = {}
for name, theta in [("plain", np.full(Nl, th)), ("mirrored_on_stretch", np.where(S, -th, th)),
                    ("plain_with_edge_flips", None)]:
    if theta is None:
        U = line_step(np.full(Nl, th))
        Ef = np.ones(2*Nl)
        for x in range(Nl):
            if S[x] != S[(x + 1) % Nl]:
                Ef[2*x+1] = -1
        U = np.diag(Ef) @ U
    else:
        U = line_step(theta)
    ev, vec = np.linalg.eig(U)
    E = np.angle(ev)
    dens = np.abs(vec[0::2])**2 + np.abs(vec[1::2])**2
    ipr = np.sum(dens**2, axis=0) / np.sum(dens, axis=0)**2
    centre = np.argmax(dens, axis=0)
    # gap of the plain walk: cos E = cos th * cos k  =>  |E| >= th and |E - pi| >= th
    ing0 = np.abs(E) < th*0.95
    ingpi = np.abs(np.abs(E) - pi) < th*0.95
    res_e[name] = {"in_gap_0": [[round(float(E[i]), 6), int(centre[i]), round(float(ipr[i]), 4)] for i in np.where(ing0)[0]],
                   "in_gap_pi": [[round(float(E[i]), 6), int(centre[i]), round(float(ipr[i]), 4)] for i in np.where(ingpi)[0]],
                   "min_abs_E": round(float(np.min(np.abs(E))), 6)}
out["e_line_mirror_stretch"] = {"N": Nl, "theta": th, "stretch": [60, 180], **res_e}

json.dump(out, open("<local-path>", "w"), indent=1, default=lambda o: o.item() if hasattr(o, "item") else str(o))
print(json.dumps(out, indent=1, default=lambda o: o.item() if hasattr(o, "item") else str(o)))

# (e2) where the in-gap states sit: weight of each gap's eigenspace near the two edges of the stretch
U = line_step(np.where(S, -th, th))
ev, vec = np.linalg.eig(U)
E = np.angle(ev)
def edge_weights(sel):
    Q, _ = np.linalg.qr(vec[:, sel])
    w = np.abs(Q)**2
    dens = w[0::2] + w[1::2]
    x = np.arange(Nl)
    near60 = dens[np.abs(x - 59.5) < 20].sum(axis=0); near180 = dens[np.abs(x - 179.5) < 20].sum(axis=0)
    return {"states": int(sel.sum()), "weight_near_edge_60": [round(float(v), 4) for v in near60],
            "weight_near_edge_180": [round(float(v), 4) for v in near180]}
out["e2_edge_weights"] = {"gap_0": edge_weights(np.abs(E) < th*0.95),
                          "gap_pi": edge_weights(np.abs(np.abs(E) - pi) < th*0.95)}
# the same for a smaller turn (one more value, not a sweep)
U2 = line_step(np.where(S, -0.15, 0.15)); E2 = np.angle(np.linalg.eigvals(U2))
out["e2_theta_0.15"] = {"in_gap_0": int(np.sum(np.abs(E2) < 0.15*0.95)), "in_gap_pi": int(np.sum(np.abs(np.abs(E2) - pi) < 0.15*0.95)),
                        "max_abs_E_in_gap0": float(np.max(np.abs(E2[np.abs(E2) < 0.15*0.95])))}
json.dump(out, open("<local-path>", "w"), indent=1, default=lambda o: o.item() if hasattr(o, "item") else str(o))
print(json.dumps({k: out[k] for k in ("e2_edge_weights", "e2_theta_0.15")}))
