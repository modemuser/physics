"""Run 1951: the cloud without the line.  AN EXPLORATION: run 1946's play-through continued.
The continued tick W_n (n = 12; also 10, 11) on E_n's lattice = E8 + M (M the lattice of the n - 8 null links).  Every chi's position
is split as c_+ rho^t u_+ + c_- rho^-t u_- + (the part in the rotating planes); the rotating part is what is left when the line is
subtracted.  Exact integers and exact arithmetic in Q(rho) (sympy); eigenvectors on the unit circle with mpmath.
Set-up copied from sims/run1946 (run.py, play_d.py, play_c_map.py); nothing imported across run folders."""
import sys
sys.dont_write_bytecode = True
import os, json, math
from fractions import Fraction as Fr
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
import numpy as np
import sympy as sp
import mpmath as mp
from physics import e8, tick, spacetime, labels

mp.mp.dps = 150
OUT = open(os.path.join(HERE, "out.txt"), "w")
RES = {}


def say(*a):
    s = " ".join(str(x) for x in a)
    print(s); OUT.write(s + "\n")


THETA = e8.THETA
CE8 = [[int(v) for v in row] for row in e8.CARTAN]
RINGS = tick.rings()
ROOTS = [r for ring in RINGS for r in ring]            # run 1946's order
IDX = {r: i for i, r in enumerate(ROOTS)}
X = sp.symbols("x")


def order_n(n):
    return (4, 2, 3, 5, 1, 6, 7, 8) + tuple(range(9, n + 1))


def step(x, C, order):
    x = list(x)
    for k in order:
        row = C[k - 1]
        x[k - 1] -= sum(row[j] * x[j] for j in range(len(x)) if row[j])
    return x


def split(x, n):
    """E8 part (simple-root coordinates) and the link part c (x_M = sum c_j n_j).  Linear, works for any ring of numbers."""
    v9 = x[8]
    e = [x[i] - v9 * THETA[i] for i in range(8)]
    v = list(x[8:])
    k = n - 8
    c = [0] * k
    c[0] = -v[0] + (v[1] if k > 1 else 0)
    for j in range(1, k):
        c[j] = (v[j + 1] if j + 1 < k else 0) - v[j]
    return e, c


def xyz4(c):
    return ((c[0] + c[1] - c[2] - c[3]) / 2, (c[0] - c[1] + c[2] - c[3]) / 2, (c[0] - c[1] - c[2] + c[3]) / 2)


def f12(v, d=12):
    return mp.nstr(v, d)


def analyse(n, full):
    k = n - 8
    C = spacetime.cartan(n)
    order = order_n(n)
    say("\n" + "=" * 110)
    say(f"E{n}: {k} null links, complement of signature ({k - 1}, 1); order as applied {order}")
    say("=" * 110)
    Wcols = [step([1 if i == j else 0 for i in range(n)], C, order) for j in range(n)]
    Wm = [[Wcols[j][i] for j in range(n)] for i in range(n)]              # integer matrix, v -> W v
    Wsp = sp.Matrix(Wm)
    Csp = sp.Matrix(C)
    assert Wsp.T * Csp * Wsp == Csp                                       # an isometry of the form
    cp = sp.Poly(Wsp.charpoly(X).as_expr(), X)
    fac = sp.factor_list(cp.as_expr())[1]
    say("  characteristic polynomial: " + " ".join(f"({sp.Poly(f, X).as_expr()})" + (f"^{m}" if m > 1 else "") for f, m in fac))
    # the Salem factor
    salem = None
    for f, m in fac:
        P = sp.Poly(f, X)
        rr = [r for r in P.nroots(n=30) if abs(sp.im(r)) < 1e-25 and sp.re(r) > 1.0001]
        if rr:
            salem = P
    p = salem
    deg = p.degree()
    pc = [int(c) for c in p.all_coeffs()]
    assert pc == pc[::-1], "reciprocal"
    rts = mp.polyroots([mp.mpf(c) for c in pc], maxsteps=2000, extraprec=2000)
    rho = max(mp.re(r) for r in rts if abs(mp.im(r)) < mp.mpf(10) ** -100)
    say(f"  rho = {f12(rho, 30)}; 1/rho = {f12(1 / rho, 30)}; ln rho = {f12(mp.log(rho), 15)}")

    # ---- exact eigenvector in Q(rho): u(x) = sum_m a_m sum_{i < m} x^(m-1-i) W^i e  (the quotient chi(W) - chi(x) by W - x)
    acoef = [int(c) for c in cp.all_coeffs()][::-1]                       # a_0 .. a_n
    def quot_vec(e):
        pw = [list(e)]
        for _ in range(n):
            v = pw[-1]
            pw.append([sum(Wm[i][j] * v[j] for j in range(n)) for i in range(n)])
        return pw
    def exact_u(e):
        pw = quot_vec(e)
        out = []
        for i in range(n):
            poly = sp.Poly(0, X, domain="QQ")
            for m in range(1, n + 1):
                if acoef[m] == 0:
                    continue
                for ii in range(m):
                    if pw[ii][i]:
                        poly = poly + sp.Poly(acoef[m] * pw[ii][i] * X ** (m - 1 - ii), X, domain="QQ")
            out.append(poly.rem(p))
        return out
    red = lambda q: sp.Poly(q, X, domain="QQ").rem(p)
    mul = lambda a, b: (a * b).rem(p)
    inv = lambda a: sp.Poly(sp.invert(a.as_expr(), p.as_expr(), X), X, domain="QQ")
    for j0 in range(n - 1, -1, -1):
        u = exact_u([1 if i == j0 else 0 for i in range(n)])
        if any(not q.is_zero for q in u):
            break
    xP = sp.Poly(X, X, domain="QQ")
    Wu = [sum((u[j] * Wm[i][j] for j in range(n)), sp.Poly(0, X, domain="QQ")) for i in range(n)]
    assert all((Wu[i] - mul(xP, u[i])).rem(p).is_zero for i in range(n))
    eu, cu = split(u, n)
    s = inv(cu[0])
    u = [mul(q, s) for q in u]
    eu, cu = split(u, n)
    link_ok = all((cu[j] - red(X ** j)).is_zero for j in range(k))
    formP = lambda a, b: sum((mul(a[i], b[j]) * C[i][j] for i in range(n) for j in range(n) if C[i][j]), sp.Poly(0, X, domain="QQ")).rem(p)
    null_plus = formP(u, u).is_zero
    xinv = inv(xP)
    conj = lambda q: sp.Poly(q.as_expr().subs(X, xinv.as_expr()), X, domain="QQ").rem(p)     # rho -> 1/rho
    um = [conj(q) for q in u]
    Wum = [sum((um[j] * Wm[i][j] for j in range(n)), sp.Poly(0, X, domain="QQ")) for i in range(n)]
    assert all((Wum[i] - mul(xinv, um[i])).rem(p).is_zero for i in range(n))
    eum, cum = split(um, n)
    null_minus = formP(um, um).is_zero
    linkm_ok = all((cum[j] - red(xinv.as_expr() ** j)).is_zero for j in range(k))
    upm = formP(u, um)
    say(f"  EXACT in Q(rho) (integers modulo the degree-{deg} factor): W u_+ = rho u_+: True; u_- = u_+ with rho -> 1/rho, W u_- = u_-/rho: True")
    say(f"    <u_+, u_+> = 0: {null_plus}; <u_-, u_-> = 0: {null_minus}; link part of u_+ = (1, rho, .., rho^{k - 1}): {link_ok}; of u_- = (1, 1/rho, ..): {linkm_ok}")
    ev = lambda q: mp.polyval([mp.mpf(sp.Rational(c).p) / mp.mpf(sp.Rational(c).q) for c in q.all_coeffs()], rho)
    upm_f = ev(upm)
    say(f"    <u_+, u_-> = {upm.as_expr()} = {f12(upm_f, 15)}")
    # E8 and link parts in the form's sense
    def ip8(a, b):
        return sum(a[i] * CE8[i][j] * b[j] for i in range(8) for j in range(8) if CE8[i][j])
    up_f = [ev(q) for q in u]; um_f = [ev(q) for q in um]
    for nm, vec in (("u_+", up_f), ("u_-", um_f)):
        ee, cc = split(vec, n)
        S = sum(cc)
        e8n = ip8(ee, ee); sq = sum(z * z for z in cc); spc = sq - S * S / k; tim = -(k - 1) * S * S / k
        say(f"    {nm}: <E8 part>^2 = {f12(e8n)}; link part: space {f12(spc)} + time {f12(tim)} = {f12(spc + tim)}; sum = {mp.nstr(e8n + spc + tim, 5)} "
            f"(half and half: E8 = -links); share of the positive norm in E8: {f12(e8n / (e8n + spc), 6)}")
        sv = [z - S / k for z in cc]
        nn = mp.sqrt(sum(z * z for z in sv))
        if k == 4:
            xx = xyz4(cc); nx = mp.sqrt(sum(z * z for z in xx))
            say(f"      space direction cosines of its link part: {[f12(abs(z) / nx, 6) for z in xx]} (signs {['+' if z > 0 else '-' for z in xx]}); "
                f"speed relative to w: {f12(nn / mp.sqrt((k - 1) * S * S / k), 9)}")
    # k: c_+ = <chi, k>
    kvec = [mul(q, inv(upm)) for q in eum]                                # E8 part of u_- over <u_+, u_->
    kminus = [mul(q, inv(upm)) for q in eu]                               # c_- = <chi, kminus>
    k_f = [ev(q) for q in kvec]; km_f = [ev(q) for q in kminus]
    if full:
        say("    c_+(chi) = <chi, k>, k = (E8 part of u_-)/<u_+, u_->, in E8's simple-root coordinates, each a polynomial in rho of degree < 10 with rational coefficients:")
        for i in range(8):
            say(f"      k_{i + 1} = {kvec[i].as_expr()}  = {f12(k_f[i], 15)}")
        RES["k_exact"] = [str(q.as_expr()) for q in kvec]
        RES["k_float"] = [float(v) for v in k_f]
    # ---- the unit circle
    lam_all = []
    for f, m in fac:
        P = sp.Poly(f, X)
        cc = [mp.mpf(int(c)) for c in P.all_coeffs()]
        if P.degree() == 1:
            lam_all += [(-cc[1] / cc[0], P)] * m
        else:
            lam_all += [(r, P) for r in mp.polyroots(cc, maxsteps=2000, extraprec=2000)] * m
    uni = [(l, P) for l, P in lam_all if abs(abs(l) - 1) < mp.mpf(10) ** -60]
    assert len(uni) == n - 2
    say(f"  eigenvalues: rho, 1/rho and {len(uni)} on the unit circle (|lambda| - 1 below 1e-60 for each)")
    def num_u(lam):
        best = None
        for j0 in range(n):
            pw = quot_vec([1 if i == j0 else 0 for i in range(n)])
            z = [mp.mpc(0)] * n
            for m in range(1, n + 1):
                if acoef[m] == 0:
                    continue
                for ii in range(m):
                    cf = acoef[m] * lam ** (m - 1 - ii)
                    for i in range(n):
                        if pw[ii][i]:
                            z[i] += cf * pw[ii][i]
            nz = sum(abs(q) ** 2 for q in z)
            if best is None or nz > best[0]:
                best = (nz, z)
        return best[1]
    H = lambda a, b: sum(a[i] * C[i][j] * mp.conj(b[j]) for i in range(n) for j in range(n) if C[i][j])
    modes = []
    for lam, P in uni:
        z = num_u(lam)
        res = max(abs(sum(Wm[i][j] * z[j] for j in range(n)) - lam * z[i]) for i in range(n))
        assert res < mp.mpf(10) ** -100, res
        N = mp.re(H(z, z))
        z = [q / mp.sqrt(N) for q in z]
        assert N > 0
        modes.append(dict(lam=lam, z=z, P=P, ang=mp.arg(lam) / (2 * mp.pi)))
    modes.sort(key=lambda d: (abs(d["ang"]), -d["ang"]))
    # orthogonality
    mx = 0
    for a in range(len(modes)):
        for b in range(len(modes)):
            if a != b:
                mx = max(mx, abs(H(modes[a]["z"], modes[b]["z"])))
        mx = max(mx, abs(H(up_f, modes[a]["z"])), abs(H(um_f, modes[a]["z"])))
    say(f"  the rotating eigenvectors are orthogonal to each other and to u_+, u_- for the form (largest product {mp.nstr(mx, 3)}); each has positive norm: True")
    say("  angle (fraction of a turn, 12 digits) | factor | E8 share | link space share | link time share | what its plane draws in the links' space (two half axes) | time amplitude")
    planes = []
    for d in modes:
        if d["ang"] < 0:
            continue
        z = d["z"]
        ee, cc = split(z, n)
        S = sum(cc)
        e8n = mp.re(sum(ee[i] * CE8[i][j] * mp.conj(ee[j]) for i in range(8) for j in range(8) if CE8[i][j]))
        sq = sum(abs(q) ** 2 for q in cc); spc = sq - abs(S) ** 2 / k; tim = -(k - 1) * abs(S) ** 2 / k
        sv = np.array([[float(mp.re(q - S / k)), float(mp.im(q - S / k))] for q in cc])   # k x 2: Re and Im of the space part
        svals = np.linalg.svd(sv, compute_uv=False)
        is_real = abs(mp.im(d["lam"])) < mp.mpf(10) ** -60
        planes.append(dict(angle=f12(d["ang"], 12), factor=str(d["P"].as_expr()), e8=float(e8n), space=float(spc), time=float(tim),
                           half_axes=[float(v) for v in svals], real=bool(is_real)))
        say(f"    {f12(d['ang'], 12):>16s} | {'Salem' if d['P'] == p else str(d['P'].as_expr()):9s} | {float(e8n):.6f} | {float(spc):.6f} | {float(tim):+.6f} | "
            f"{[round(float(v), 6) for v in svals]} | {float(mp.sqrt((k - 1) / mp.mpf(k)) * abs(S)):.6f}" + ("  (a real eigenvector: a flip every tick, one direction)" if is_real else ""))
    # are the Salem angles rational?  minimal polynomial is not cyclotomic
    cyc = any((sp.Poly(sp.cyclotomic_poly(m, X), X) == p) for m in range(1, 200))
    say(f"  the degree-{deg} factor is not a cyclotomic polynomial (m up to 199): {not cyc}; it has a root off the circle, so none of its roots is a root of unity (they are conjugate): the angles are not rational")
    RES[f"E{n}"] = dict(charpoly=str(cp.as_expr()), rho=f12(rho, 30), planes=planes, upm=float(upm_f))

    # ---- decompose all 240
    a_list, cp_list, cm_list = [], [], []
    worst = 0
    for r in ROOTS:
        v = [mp.mpf(q) for q in r] + [mp.mpf(0)] * (n - 8)
        cpl = H(v, um_f) / upm_f; cmi = H(v, up_f) / upm_f
        aa = [H(v, d["z"]) for d in modes]
        rec = [cpl * up_f[i] + cmi * um_f[i] + sum(aa[j] * modes[j]["z"][i] for j in range(len(modes))) for i in range(n)]
        worst = max(worst, max(abs(rec[i] - v[i]) for i in range(n)))
        a_list.append(aa); cp_list.append(mp.re(cpl)); cm_list.append(mp.re(cmi))
        assert abs(mp.re(cpl) - sum(r[i] * CE8[i][j] * k_f[j] for i in range(8) for j in range(8))) < mp.mpf(10) ** -100
    say(f"  every chi = c_+ u_+ + c_- u_- + sum of its parts in the rotating planes: largest error over 240 x {n} coordinates: {mp.nstr(worst, 3)}")
    say(f"  c_+ non-zero for all 240: {all(abs(c) > mp.mpf(10) ** -50 for c in cp_list)} (smallest |c_+| = {f12(min(abs(c) for c in cp_list), 8)}, largest {f12(max(abs(c) for c in cp_list), 8)}); "
        f"c_- non-zero for all: {all(abs(c) > mp.mpf(10) ** -50 for c in cm_list)}; forward (c_+ > 0): {sum(1 for c in cp_list if c > 0)}, backward: {sum(1 for c in cp_list if c < 0)}")
    opp = all(abs(cp_list[IDX[e8.neg(r)]] + cp_list[IDX[r]]) < mp.mpf(10) ** -100 for r in ROOTS)
    say(f"  c_+(-chi) = -c_+(chi) for all (linearity): {opp}: the backward 120 are exactly the opposites of the forward 120")
    rot2 = [2 - 2 * cp_list[i] * cm_list[i] * upm_f for i in range(240)]
    chk = max(abs(rot2[i] - sum(abs(a) ** 2 for a in a_list[i])) for i in range(240))
    say(f"  length of the rotating part for the form (constant in t): |R|^2 = 2 - 2 c_+ c_- <u_+, u_-> = sum |a|^2 (error {mp.nstr(chk, 3)}); over the 240: from {f12(min(rot2), 8)} to {f12(max(rot2), 8)}; "
        f"sign of c_+ c_-: {Counter('+' if cp_list[i] * cm_list[i] > 0 else '-' for i in range(240))}")
    # ---- numpy
    A = np.array([[complex(a) for a in row] for row in a_list])                   # 240 x m
    LAM = np.array([complex(d["lam"]) for d in modes])
    ANG = np.array([float(d["ang"]) for d in modes])
    CZ = np.array([[complex(q) for q in split(d["z"], n)[1]] for d in modes])     # m x k: link parts
    EZ = np.array([[complex(q) for q in split(d["z"], n)[0]] for d in modes])
    cpl = np.array([float(c) for c in cp_list]); cmi = np.array([float(c) for c in cm_list])
    PJ = np.eye(k) - np.ones((k, k)) / k                                           # space: perpendicular to w (Euclidean in the link coefficients)
    def rot_links(t):
        ph = np.exp(2j * np.pi * ((ANG * t) % 1.0))
        return ((A * ph) @ CZ).real                                               # 240 x k
    # check against the exact integers at several ticks
    upl = [rho ** j for j in range(k)]; uml = [rho ** (-j) for j in range(k)]
    worst = 0
    for r in (ROOTS[0], ROOTS[57], ROOTS[133], ROOTS[239]):
        x = list(r) + [0] * (n - 8)
        i = IDX[r]
        for t in range(601):
            if t in (0, 1, 7, 30, 120, 600):
                c = split(x, n)[1]
                ex = [mp.mpf(c[j]) - cp_list[i] * rho ** t * upl[j] - cm_list[i] * rho ** (-t) * uml[j] for j in range(k)]
                got = rot_links(t)[i]
                worst = max(worst, max(abs(float(ex[j]) - got[j]) for j in range(k)))
            x = step(x, C, order)
    say(f"  check: exact integer path minus c_+ rho^t u_+ - c_- rho^-t u_- (150 digits) against the sum over the rotating planes, 4 chi x t = 0, 1, 7, 30, 120, 600: largest difference {worst:.2e}")
    return dict(n=n, k=k, C=C, order=order, rho=rho, A=A, LAM=LAM, ANG=ANG, CZ=CZ, EZ=EZ, cp=cpl, cm=cmi, PJ=PJ, rot_links=rot_links, modes=modes,
                up=up_f, um=um_f, upm=upm_f, kf=k_f, kmf=km_f, Wm=Wm, Wsp=Wsp, Csp=Csp, p=p, rot2=[float(v) for v in rot2])


def cloud_stats(D, label, scale=None, T=600):
    """Transverse cloud in the links' space.  scale: optional function t -> array(240) of factors (the ruler)."""
    k = D["k"]
    evs, rmax, rrms, trms, radii_pool = [], [], [], [], []
    cov_sum = np.zeros((k, k))
    for t in range(T + 1):
        R = D["rot_links"](t)
        if scale is not None:
            R = R * scale(t)[:, None]
        Sp = R @ D["PJ"]                               # space parts (k coordinates, sum zero)
        tm = math.sqrt((k - 1) / k) * R.sum(axis=1)
        cov = Sp.T @ Sp / 240
        cov_sum += cov
        w = np.sort(np.linalg.eigvalsh(cov))[::-1][:k - 1]
        evs.append(np.sqrt(np.clip(w, 0, None)))
        rad = np.sqrt((Sp ** 2).sum(axis=1))
        rmax.append(rad.max()); rrms.append(math.sqrt((rad ** 2).mean())); trms.append(math.sqrt((tm ** 2).mean()))
        if t % 7 == 0:
            radii_pool.append(rad)
    evs = np.array(evs)
    covm = cov_sum / (T + 1)
    wv, vv = np.linalg.eigh(covm)
    oi = np.argsort(wv)[::-1][:k - 1]
    say(f"  [{label}] t = 0..{T}: largest radius over all chi and ticks: {max(rmax):.4f}; rms radius: min {min(rrms):.4f}, mean {np.mean(rrms):.4f}, max {max(rrms):.4f}; rms of the time part: mean {np.mean(trms):.4f}")
    say(f"    principal rms radii tick by tick (largest, .., smallest): at t = 0: {np.round(evs[0], 4).tolist()}; t = 1: {np.round(evs[1], 4).tolist()}; t = 2: {np.round(evs[2], 4).tolist()}; "
        f"t = 5: {np.round(evs[5], 4).tolist()}; t = 30: {np.round(evs[30], 4).tolist()}; t = 600: {np.round(evs[T], 4).tolist()}")
    say(f"    their ranges over t: " + "; ".join(f"axis {j + 1}: {evs[:, j].min():.4f} .. {evs[:, j].max():.4f} (mean {evs[:, j].mean():.4f})" for j in range(k - 1)))
    say(f"    time-averaged second moments: principal rms radii {np.round(np.sqrt(wv[oi]), 4).tolist()}; ratio of variances largest/smallest: {wv[oi[0]] / wv[oi[-1]]:.3f}")
    if k == 4:
        B = np.array([[.5, .5, -.5, -.5], [.5, -.5, .5, -.5], [.5, -.5, -.5, .5]])
        axes = [np.round(B @ vv[:, j], 4).tolist() for j in oi]
        say(f"    their axes in (x, y, z): {axes}")
    pool = np.concatenate(radii_pool)
    q = np.quantile(pool / pool.max(), [0.05, 0.25, 0.5, 0.75, 0.95])
    hist = np.histogram(pool / pool.max(), bins=10, range=(0, 1))[0]
    say(f"    radii pooled over every 7th tick, over the largest: quantiles 5, 25, 50, 75, 95 per cent: {np.round(q, 3).tolist()}; "
        f"histogram in tenths: {hist.tolist()}; coefficient of variation of the radius: {pool.std() / pool.mean():.3f}")
    return dict(rmax=float(max(rmax)), rrms_mean=float(np.mean(rrms)), principal_mean=[float(v) for v in np.sqrt(wv[oi])],
                ratio=float(wv[oi[0]] / wv[oi[-1]]), quantiles=[float(v) for v in q], hist=[int(v) for v in hist], evs0=evs[0].tolist(),
                ev_ranges=[[float(evs[:, j].min()), float(evs[:, j].max())] for j in range(k - 1)], cv=float(pool.std() / pool.mean()))


# =====================================================================================================================
say("RUN 1951: the cloud without the line (an exploration; the continued tick W_n is run 1946's play-through, node 9's full reflection).")
D12 = analyse(12, True)
n, k = 12, 4

# ---- 1b. the third of a turn, exactly
say("\n--- the factor x^2 + x + 1 at E12, exactly (rational arithmetic)")
Wsp, Csp = D12["Wsp"], D12["Csp"]
NS = (Wsp ** 2 + Wsp + sp.eye(12)).nullspace()
say(f"  kernel of W^2 + W + 1: dimension {len(NS)}")
v1 = NS[0] * sp.ilcm(*[sp.Rational(q).q for q in NS[0]])
g = sp.igcd(*[int(q) for q in v1]); v1 = v1 / g
v2 = Wsp * v1
say(f"  a lattice vector in it, E12 simple-root coordinates: v = {list(v1)}; W v = {list(v2)}; W^2 v = -v - W v: {Wsp * v2 == -v1 - v2}")
G = sp.Matrix([[(a.T * Csp * b)[0] for b in (v1, v2)] for a in (v1, v2)])
say(f"  Gram of (v, W v) for E12's form: {G.tolist()} (an A2 triangle scaled by {G[0, 0] / 2}: {G == (G[0, 0] / 2) * sp.Matrix([[2, -1], [-1, 2]])})")
parts = []
for v in (v1, v2):
    ee, cc = split(list(v), 12)
    parts.append((ee, cc))
    say(f"    E8 part {ee} (norm {sum(ee[i] * CE8[i][j] * ee[j] for i in range(8) for j in range(8))}); link part c = {cc} (form {sum(q * q for q in cc) - sum(cc) ** 2}; "
        f"space^2 = {sum(q * q for q in cc) - sp.Rational(sum(cc) ** 2, 4)}, time^2 = {sp.Rational(3 * sum(cc) ** 2, 4)}; x, y, z = {xyz4(cc)})")
inM = all(all(q == 0 for q in pe) for pe, _ in parts)
say(f"  the plane lies inside M (E8 parts zero): {inM}")
GM = sp.Matrix([[sum(a[1][i] * b[1][i] for i in range(4)) - sum(a[1]) * sum(b[1]) for b in parts] for a in parts])
GE = sp.Matrix([[sum(a[0][i] * CE8[i][j] * b[0][j] for i in range(8) for j in range(8)) for b in parts] for a in parts])
say(f"  Gram of the E8 parts: {GE.tolist()}; Gram of the link parts (M's form): {GM.tolist()}; shares of the plane's norm: E8 {GE[0, 0] / G[0, 0]}, links {GM[0, 0] / G[0, 0]}")
cmat = sp.Matrix([list(pp[1]) for pp in parts])
say(f"  its shadow on the links: rank {cmat.rank()}; time parts (sum of c): {[sum(pp[1]) for pp in parts]}; "
    f"space shadow: rank {sp.Matrix([list(xyz4(pp[1])) for pp in parts]).rank()}")
# the turn of the links alone
say("  for comparison, the turn of the links alone (s_10 s_11 s_12: link 1's content to 4, 4 to 3, 3 to 2, 2 to 1) is a 4-cycle: in space an improper turn of order 4 (a quarter turn with a mirror), not a third of a turn;")
say("  M is not invariant under W_12 (the hop mixes E8 and link 1), so no plane of M is turned into itself.")
Tm = sp.Matrix([[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0]])
Bx = sp.Matrix([[1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]) / 2
Rsp = Bx * Tm * Bx.T
say(f"    the link turn on (x, y, z): {Rsp.tolist()}, determinant {Rsp.det()}, order 4: {Rsp ** 4 == sp.eye(3) and Rsp ** 2 != sp.eye(3)}")
RES["third"] = dict(v=[int(q) for q in v1], gram=str(G.tolist()), in_M=bool(inM), e8_share=str(GE[0, 0] / G[0, 0]), link_share=str(GM[0, 0] / G[0, 0]))

# ---- 2. subtract the line
say("\n--- 2. subtract the line: the rotating parts of the 240 chi, projected on the links (3 + 1) and on space (perpendicular to w)")
R0 = D12["rot_links"](0)
pl = np.array([[float(D12["rho"]) ** j for j in range(4)], [float(D12["rho"]) ** (-j) for j in range(4)]])
resid = R0 - (R0 @ np.linalg.pinv(pl)) @ pl
say(f"  at t = 0 the link part is zero, so the rotating part's shadow is minus the line's: it lies in the plane of the link parts of u_+ and u_-: largest distance from that plane: {np.abs(resid).max():.2e}")
ST12 = cloud_stats(D12, "E12 raw")
# bound
bound = (np.abs(D12["A"]) @ np.sqrt((np.abs(D12["CZ"] @ D12["PJ"]) ** 2).sum(axis=1)))
say(f"  bound by hand: |space part of R(t)| <= sum over the ten eigenvectors of |a| |space shadow|: over the 240: {bound.min():.4f} .. {bound.max():.4f} (largest attained in 0..600: {ST12['rmax']:.4f})")
# dimension of the cloud
for t in (0, 1, 2, 3, 4, 10, 100):
    R = D12["rot_links"](t)
    sv = np.linalg.svd(R, compute_uv=False)
    say(f"    t = {t:3d}: singular values of the 240 x 4 table of link parts: {np.round(sv, 4).tolist()}")
# infinite-time average, by plane
say("  the long-run average of the second moments (each plane contributes its own ellipse; cross terms average out): share of the transverse space variance by plane:")
Ssp = D12["CZ"] @ D12["PJ"]
tot = 0; per = []
for j in range(len(D12["ANG"])):
    wgt = (np.abs(D12["A"][:, j]) ** 2).mean() * (np.abs(Ssp[j]) ** 2).sum()
    per.append(wgt); tot += wgt
for j in range(len(D12["ANG"])):
    if D12["ANG"][j] > 0:
        say(f"    angle {D12['ANG'][j]:.6f}: {(per[j] + per[j + 1]) / tot:.4f}   (mean |a|^2 over the 240: {(np.abs(D12['A'][:, j]) ** 2).mean():.6f})")
say(f"    long-run rms radius: {math.sqrt(tot):.4f}")
# returns
say("  how it moves: five angles, four of them irrational: no exact return.  Near-returns (largest |lambda^t - 1| over the five planes), t up to 10^6:")
ang5 = D12["ANG"][D12["ANG"] > 0]
tt = np.arange(1, 1000001)
dev = np.zeros(len(tt))
for a in ang5:
    fr = (a * tt) % 1.0
    dev = np.maximum(dev, 2 * np.abs(np.sin(np.pi * fr)))
best = []
cur = 10
for i in range(len(tt)):
    if dev[i] < cur:
        cur = dev[i]; best.append((int(tt[i]), float(dev[i])))
rms0 = math.sqrt(((R0 @ D12["PJ"]) ** 2).sum(axis=1).mean())
rows = []
for t_, dv in best:
    Rt = D12["rot_links"](t_)
    dd = math.sqrt((((Rt - R0) @ D12["PJ"]) ** 2).sum(axis=1).mean())
    rows.append((t_, dv, dd / (math.sqrt(2) * ST12["rrms_mean"])))
say("    record near-returns: tick | largest phase miss | rms displacement of the cloud from its t = 0 shape over (sqrt 2 x mean rms radius): " +
    "; ".join(f"{t_} | {dv:.4f} | {dd:.4f}" for t_, dv, dd in rows))
within = [(t_, dd) for t_, dv, dd in rows if t_ <= 600]
dds = []
for t_ in range(1, 601):
    Rt = D12["rot_links"](t_)
    dds.append(math.sqrt((((Rt - R0) @ D12["PJ"]) ** 2).sum(axis=1).mean()) / (math.sqrt(2) * ST12["rrms_mean"]))
bt = int(np.argmin(dds)) + 1
say(f"    within 600 ticks the cloud's space shape comes closest to its t = 0 shape at tick {bt}: {min(dds):.4f} (1 = unrelated shapes); ticks below 0.5: {[i + 1 for i, v in enumerate(dds) if v < 0.5][:20]}")
RES["returns"] = dict(records=rows[:40], best_in_600=[bt, float(min(dds))])
RES["cloud_E12"] = ST12

# ---- 3. the forward half by kind
say("\n--- 3. the forward half (c_+ > 0) by kind")
cp12 = D12["cp"]
fwd = [cp12[i] > 0 for i in range(240)]
tab_tf, tab_old, tab_cls = defaultdict(lambda: [0, 0]), defaultdict(lambda: [0, 0]), defaultdict(lambda: [0, 0])
LAB = [labels.tick_frame_label(r) for r in ROOTS]
OLD = [labels.old_label(r) for r in ROOTS]
for i, r in enumerate(ROOTS):
    j = 0 if fwd[i] else 1
    tab_tf[LAB[i].kind][j] += 1
    tab_old[OLD[i].kind][j] += 1
    tab_cls[(tick.counts(r), tick.day_sum(r))][j] += 1
say("  tick's-frame labels (reading A): kind | forward | backward")
for kd in sorted(tab_tf):
    say(f"    {kd:14s} | {tab_tf[kd][0]:3d} | {tab_tf[kd][1]:3d}")
say("  old labels (reading B, the default labels): kind | forward | backward")
for kd in sorted(tab_old, key=str):
    say(f"    {str(kd):14s} | {tab_old[kd][0]:3d} | {tab_old[kd][1]:3d}")
say("  class of counts (E, Q), day sum f | forward | backward")
for kd in sorted(tab_cls):
    say(f"    {str(kd):16s} | {tab_cls[kd][0]:3d} | {tab_cls[kd][1]:3d}")
RES["forward_by_kind_tick_frame"] = {kk: v for kk, v in tab_tf.items()}
RES["forward_by_kind_old"] = {str(kk): v for kk, v in tab_old.items()}
RES["forward_by_class"] = {str(kk): v for kk, v in tab_cls.items()}
# candidate rules
def agree(vals, name):
    nz = [(i, v) for i, v in enumerate(vals) if v != 0]
    ag = sum(1 for i, v in nz if (v > 0) == fwd[i])
    say(f"    sign of {name}: defined on {len(nz)} chi; agrees with forward on {ag}, opposite on {len(nz) - ag}")
    return ag, len(nz)
say("  candidate rules for the sign of c_+:")
agree([tick.day_sum(r) for r in ROOTS], "the day sum f = <chi, b>")
agree([LAB[i].Y for i in range(240)], "the hypercharge Y (tick's frame)")
agree([LAB[i].charge for i in range(240)], "the charge (tick's frame)")
agree([OLD[i].charge for i in range(240)], "the charge (old labels)")
agree([e8.inner(r, THETA) for r in ROOTS], "<chi, theta> (the first bit g_0)")
agree([sum(r) for r in ROOTS], "the height (sum of simple-root coordinates)")
agree([tick.bits(r)[1] for r in ROOTS], "the bit g_1")
bvec = tick.day_vector()
kf = np.array([float(v) for v in D12["kf"]]); kmf = np.array([float(v) for v in D12["kmf"]])
C8 = np.array(CE8, dtype=float)
ipf = lambda a, b: float(np.array(a, dtype=float) @ C8 @ np.array(b, dtype=float))
cosang = lambda a, b: ipf(a, b) / math.sqrt(ipf(a, a) * ipf(b, b))
say(f"  k (c_+ = <chi, k>): <k, k> = {ipf(kf, kf):.8f}; cosine with the day vector b: {cosang(kf, bvec):.6f}; with theta: {cosang(kf, THETA):.6f}; "
    f"<k, b> = {ipf(kf, bvec):.6f}; <k, theta> = c_+(theta) = {ipf(kf, THETA):.6f}")
say(f"  k_- (c_- = <chi, k_->): <k_-, k_-> = {ipf(kmf, kmf):.8f}; cosine with b: {cosang(kmf, bvec):.6f}; with theta: {cosang(kmf, THETA):.6f}; cosine of k with k_-: {cosang(kf, kmf):.6f}")
say(f"    c_+ of the eight simple roots a_1..a_8: {[round(float(ipf(np.eye(8)[i], kf)), 6) for i in range(8)]}")
# the forward half is a system of positive roots
fset = [r for i, r in enumerate(ROOTS) if fwd[i]]
fs = set(fset)
simple = [r for r in fset if not any(tuple(r[i] - s[i] for i in range(8)) in fs for s in fset)]
gram = [[e8.inner(a, b) for b in simple] for a in simple]
say(f"  the forward half is the set of roots on one side of a hyperplane that holds no root (k is regular): a system of positive roots of E8. Its simple roots (the forward chi that are not sums of two forward chi): {len(simple)}")
simple.sort(key=lambda r: cp12[IDX[r]])
for r in simple:
    i = IDX[r]
    say(f"    {r}  c_+ = {cp12[i]:.6f}  f = {tick.day_sum(r):+d}  class {tick.counts(r)}  tick's frame: {LAB[i].kind}  old: {OLD[i].kind}")
deg_ = sorted(sum(1 for b in simple if a != b and e8.inner(a, b) == -1) for a in simple)
say(f"    their diagram's degrees: {deg_} (E8's: [1, 1, 1, 2, 2, 2, 2, 3]); all mutual products 0 or -1: {all(gram[i][j] in (0, -1) for i in range(8) for j in range(8) if i != j)}")
std_pos = sum(1 for r in fset if all(v >= 0 for v in r))
say(f"    forward chi that are positive in the diagram's own sense (all simple-root coordinates >= 0): {std_pos} of 120")
hi = max(fset, key=lambda r: sum(e8.inner(r, s) >= 0 for s in simple) * 1000 + cp12[IDX[r]])
say(f"    the chi with the largest c_+: {max(fset, key=lambda r: cp12[IDX[r]])} (c_+ = {cp12.max():.6f}); theta's c_+ = {cp12[IDX[tuple(THETA)]]:.6f}")
# kind-by-kind consistency
pairs = [("Q", "Qbar"), ("u^c", "ubar(u)"), ("d^c", "dbar"), ("L", "Lbar"), ("e^c", "ebar")]
say("  particle against antiparticle, tick's-frame kinds: kind: forward/backward | its conjugate kind: forward/backward")
for a_, b_ in pairs:
    if a_ in tab_tf:
        say(f"    {a_:8s} {tab_tf[a_][0]:2d}/{tab_tf[a_][1]:2d} | {b_:8s} {tab_tf[b_][0]:2d}/{tab_tf[b_][1]:2d}")
RES["simple_roots_of_forward"] = [list(r) for r in simple]
RES["k_cos_b"] = cosang(kf, bvec); RES["k_cos_theta"] = cosang(kf, THETA)

# forward half only: the transverse cloud of one half
say("  the transverse cloud of the forward half alone (the backward half is its point reflection):")
Fi = np.array(fwd)
for t in (0, 1, 5, 30, 200, 600):
    R = D12["rot_links"](t)[Fi] @ D12["PJ"]
    cen = R.mean(axis=0)
    B = np.array([[.5, .5, -.5, -.5], [.5, -.5, .5, -.5], [.5, -.5, -.5, .5]])
    cov = (R - cen).T @ (R - cen) / 120
    w = np.sqrt(np.clip(np.sort(np.linalg.eigvalsh(cov))[::-1][:3], 0, None))
    say(f"    t = {t:3d}: centre (x, y, z) = {np.round(B @ cen, 4).tolist()} (|centre| = {np.linalg.norm(cen):.4f}); principal rms radii about the centre: {np.round(w, 4).tolist()}")
cens = np.array([np.linalg.norm((D12["rot_links"](t)[Fi] @ D12["PJ"]).mean(axis=0)) for t in range(601)])
say(f"    |centre of the forward half| over t = 0..600: min {cens.min():.4f}, mean {cens.mean():.4f}, max {cens.max():.4f}: the two halves are two overlapping clouds whose centres swing about the origin")

# ---- 4. co-moving
say("\n--- 4. the co-moving view: positions over rho^t; transverse over longitudinal")
rho_f = float(D12["rho"])
upS = np.array([rho_f ** j for j in range(4)]) @ D12["PJ"]
umS = np.array([rho_f ** (-j) for j in range(4)]) @ D12["PJ"]
say(f"    cosine between the space directions of u_+ and u_-: {float(upS @ umS / np.linalg.norm(upS) / np.linalg.norm(umS)):.6f}; |space of u_+| = {np.linalg.norm(upS):.6f}, |space of u_-| = {np.linalg.norm(umS):.6f}")
for t in (0, 5, 10, 20, 30, 60, 120, 600):
    R = D12["rot_links"](t) @ D12["PJ"]
    trans_rms = math.sqrt((R ** 2).sum(axis=1).mean()); trans_max = math.sqrt((R ** 2).sum(axis=1).max())
    ln_long_rms = math.log(math.sqrt((cp12 ** 2).mean()) * np.linalg.norm(upS)) + t * math.log(rho_f)
    ln_long_max = math.log(np.abs(cp12).max() * np.linalg.norm(upS)) + t * math.log(rho_f)
    shr = math.sqrt((D12["cm"] ** 2).mean()) * np.linalg.norm(umS) * rho_f ** (-t)
    say(f"    t = {t:3d}: transverse rms {trans_rms:.4f} (max {trans_max:.4f}); longitudinal rms 10^{ln_long_rms / math.log(10):.3f}; transverse/longitudinal: rms 10^{(math.log(trans_rms) - ln_long_rms) / math.log(10):.3f}, "
        f"max/max 10^{(math.log(trans_max) - ln_long_max) / math.log(10):.3f}; the shrinking mode's rms: {shr:.3e}")
say("    in the frame that grows with the line (everything over rho^t) the steady picture is 240 points ON the line at c_+ (120 distinct |c_+|); the transverse part is a fossil shrinking as rho^-t.")
tcross = next(t for t in range(200) if math.sqrt(((D12["rot_links"](t) @ D12["PJ"]) ** 2).sum(axis=1).mean()) < math.sqrt((cp12 ** 2).mean()) * np.linalg.norm(upS) * rho_f ** t)
say(f"    the line's rms passes the transverse rms at tick {tcross}")
amps = np.sort(np.abs(cp12))
say(f"    |c_+| over the 240: min {amps[0]:.6f}, quartiles {amps[60]:.6f}, {amps[120]:.6f}, {amps[180]:.6f}, max {amps[-1]:.6f}; distinct to 9 digits: {len(set(np.round(amps, 9)))}")

# ---- 6. through the wall
say("\n--- 6. through the wall: time in events, lengths by each chi's own ruler (2 omega_r(t))^2 (run 1946's mapped view)")
BITS = {r: tick.bits(r) for r in ROOTS}
def Qrun(r, t):
    g = BITS[r]
    fl_, rem = divmod(t, 30)
    return fl_ * sum(1 for x in g if x) + sum(1 for x in g[:rem] if x)
def ruler(t):
    if t == 0:
        return np.zeros(240)
    return np.array([(2 * Qrun(r, t) / t) ** 2 for r in ROOTS])
STM = cloud_stats(D12, "E12 through the wall (ruled lengths)", scale=ruler)
say("    time: tick t is 19 t/40 world events (21 t/40 of world own time): the angles per world event are the angles per tick x 40/19: "
    + ", ".join(f"{a * 40 / 19:.6f}" for a in ang5) + " of a turn (the third becomes 40/57).")
cl_r = defaultdict(list)
R300 = np.sqrt((((D12["rot_links"](300)) @ D12["PJ"]) ** 2).sum(axis=1))
mean_rad = np.zeros(240)
for t in range(0, 601):
    mean_rad += (((D12["rot_links"](t)) @ D12["PJ"]) ** 2).sum(axis=1)
mean_rad = np.sqrt(mean_rad / 601)
for i, r in enumerate(ROOTS):
    cl_r[tick.counts(r)].append(mean_rad[i])
say("    by class of counts: class | chi | raw rms transverse radius over t (mean of the class) | ruler (2 omega)^2 | ruled")
for cl in sorted(cl_r):
    om = cl[1] / 30
    say(f"      {str(cl):9s} | {len(cl_r[cl]):3d} | {np.mean(cl_r[cl]):.4f} | {(2 * om) ** 2:.4f} | {np.mean(cl_r[cl]) * (2 * om) ** 2:.4f}")
RES["cloud_E12_mapped"] = STM

# ---- 5. E10, E11
for nn in (10, 11):
    Dn = analyse(nn, False)
    say(f"\n--- the same subtraction at E{nn}")
    RES[f"cloud_E{nn}"] = cloud_stats(Dn, f"E{nn} raw")
    cpn = Dn["cp"]
    same = sum(1 for i in range(240) if (cpn[i] > 0) == fwd[i])
    say(f"  forward (c_+ > 0) at E{nn}: {int((cpn > 0).sum())}; the same half as at E12 for {same} of 240 chi")
    kn = np.array([float(v) for v in Dn["kf"]])
    say(f"  its k: cosine with E12's k: {cosang(kn, kf):.6f}; with b: {cosang(kn, bvec):.6f}; with theta: {cosang(kn, THETA):.6f}")
    if nn == 11:
        j = [i for i, a in enumerate(Dn["ANG"]) if abs(abs(a) - 0.5) < 1e-9][0]
        zz = Dn["modes"][j]["z"]
        say(f"  the factor x + 1: one real eigenvector, flipped every tick; its coordinates (scaled): {[mp.nstr(mp.re(q) / mp.re(zz[-1]), 6) for q in zz]}")
        amp = np.abs(Dn["A"][:, j])
        say(f"    its amplitude over the 240: {amp.min():.4f} .. {amp.max():.4f}; values: {sorted(Counter(np.round(amp, 6)).items())[:8]}")

# ---- 4b. the line's own rest frame: space perpendicular (for M's form) to the line's time-like direction p = (1, rho, rho^2, rho^3)
say("\n--- 4b. subtract the dimension itself: the rotating parts seen in the line's own frame (the 3 directions of M perpendicular, for M's form, to the link part of u_+, which is time-like)")
GMf = np.eye(4) - np.ones((4, 4))
pv = np.array([rho_f ** j for j in range(4)])
Pp = np.eye(4) - np.outer(pv, GMf @ pv) / (pv @ GMf @ pv)             # r -> r - <r, p>/<p, p> p  (acting on column vectors)
ev_all, rr_all, along = [], [], []
covs = np.zeros((4, 4))
for t in range(601):
    R = D12["rot_links"](t)
    Rp = R @ Pp.T
    cov = Rp.T @ Rp / 240
    covs += cov
    w = np.sort(np.linalg.eigvals(cov @ GMf).real)[::-1][:3]
    ev_all.append(np.sqrt(np.clip(w, 0, None)))
    rr_all.append(np.sqrt(np.clip(np.einsum("ij,jk,ik->i", Rp, GMf, Rp), 0, None)))
    along.append(math.sqrt((((R @ GMf @ pv) ** 2).mean()) / abs(pv @ GMf @ pv)))
ev_all = np.array(ev_all); rr_all = np.array(rr_all)
wavg = np.sort(np.linalg.eigvals(covs / 601 @ GMf).real)[::-1][:3]
say(f"  radius (M's form, positive there) over all chi and t = 0..600: largest {rr_all.max():.4f}; rms {math.sqrt((rr_all ** 2).mean()):.4f}; rms of the part along the line's own time: {np.mean(along):.4f}")
say(f"  principal rms radii: t = 0: {np.round(ev_all[0], 4).tolist()}; t = 5: {np.round(ev_all[5], 4).tolist()}; t = 30: {np.round(ev_all[30], 4).tolist()}; t = 600: {np.round(ev_all[600], 4).tolist()}; "
    f"means over t: {np.round(ev_all.mean(axis=0), 4).tolist()}; of the time-averaged second moments: {np.round(np.sqrt(wavg), 4).tolist()} (variance ratio {wavg[0] / wavg[2]:.3f})")
pool = rr_all[::7].ravel()
say(f"  radii over the largest: quantiles 5, 25, 50, 75, 95 per cent: {np.round(np.quantile(pool / pool.max(), [.05, .25, .5, .75, .95]), 3).tolist()}; coefficient of variation {pool.std() / pool.mean():.3f} "
    f"(a thin shell: 0; a uniform ball: 0.258; a Gaussian blob: 0.422)")
say(f"  at t = 0 this cloud is flat: the shadow of -c_- u_- alone, ONE direction: second and third principal radii {ev_all[0][1]:.2e}, {ev_all[0][2]:.2e}")
RES["line_frame"] = dict(rmax=float(rr_all.max()), rms=float(math.sqrt((rr_all ** 2).mean())), principal_avg=[float(v) for v in np.sqrt(wavg)], cv=float(pool.std() / pool.mean()))

# ---- page data
PAGE = dict(ang=[float(a) for a in D12["ANG"]],
            a=[[[round(float(z.real), 7), round(float(z.imag), 7)] for z in row] for row in D12["A"]],
            cz=[[[round(float(z.real), 7), round(float(z.imag), 7)] for z in row] for row in D12["CZ"]],
            cp=[round(float(v), 8) for v in D12["cp"]], cm=[round(float(v), 8) for v in D12["cm"]], rho=rho_f,
            kind=[LAB[i].kind for i in range(240)], old=[str(OLD[i].kind) for i in range(240)],
            cls=[list(tick.counts(r)) for r in ROOTS], f=[tick.day_sum(r) for r in ROOTS])
json.dump(PAGE, open(os.path.join(HERE, "page_data.json"), "w"), separators=(",", ":"))
json.dump(RES, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
say("\nwritten: out.txt, results.json, page_data.json")
OUT.close()
