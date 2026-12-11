"""Run 1845: four-tick day on the project's walks. Setup copied from run 1844 (read-only use of lib_batch9); nothing is written outside sims/run1845."""
import sys, json, collections, itertools, time
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>')
sys.path.insert(0, '<local-path>')
from lib_batch9 import *
import numpy as np, sympy as sp
import lib1659 as LB
np.set_printoptions(linewidth=200, precision=5, suppress=True)
RES = {}; OUT = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); OUT.append(s)

# ---------- setup from run 1844
B_ = BASIS_MAT12; Bt = B_.T.astype(float); Bti = np.linalg.inv(Bt)
def split(M): return np.rint(Bti @ M @ Bt).astype(np.int64)
C8o = word12(OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = THETA8
def beta(j): return -LINKS_INT[j] - th12
Tm = [split(refl12_root(beta(j)) @ C8o) for j in range(4)]
gv = Tm[0][8, :8].copy()
GAIN = np.array([int(gv @ np.array(r)) for r in ROOTS])
RI = ROOT_INDEX
Widx = [RI[tuple(int(x) for x in (W_MAT @ np.array(r)))] for r in ROOTS]
Fv = np.array([int(np.array(r) @ C8 @ B_A) for r in ROOTS])
def orbit(i):
    o = [i]
    while Widx[o[-1]] != i: o.append(Widx[o[-1]])
    return o
seen = set(); rings = []
for i in range(240):
    if i in seen: continue
    o = orbit(i); seen |= set(o); rings.append(o)
kindA = lambda i: RA['labels'][i]['kind']
clsB = lambda i: RB['labels'][i]['cls']
def ring_gains(o, start=0): L = len(o); return [int(GAIN[o[(start + t) % L]]) for t in range(30)]
def AB(g): return sum(g[1::2]), sum(g[0::2])      # A odd ticks, B even ticks (as run 1844)
say("rings", len(rings), "lengths", sorted(collections.Counter(len(o) for o in rings).items()))

# ---------- geometry
sv = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]) / 2.0
def thetas(q, kappa=0.0): return kappa + sv @ np.asarray(q, float)
dirs = {"x": [1, 0, 0], "y": [0, 1, 0], "z": [0, 0, 1], "f": [1, 1, 0], "b": [1, 1, 1]}
dirs = {k: np.array(v, float) / np.linalg.norm(v) for k, v in dirs.items()}
rng = np.random.RandomState(11)
rand_dirs = [v / np.linalg.norm(v) for v in rng.randn(30, 3)]
S8n = np.ones((8, 8)) / 4 - np.eye(8)
Rev = LB.Rev
LIGHT = 15.0      # light: omega = 15 |q| per day (1/2 cube side per tick), q in radians per cube side

# ---------- one-tick operators
def U_scat(g, th, rev):
    D = np.diag(np.r_[np.exp(1j * g * th), np.exp(-1j * g * th)]) @ S8n
    return Rev @ D if rev else D
def U_hand(g, q, G):
    k = g * np.asarray(q, float)
    return Rev @ LB.blk(LB.A_(k, G), LB.B_(k, G)) @ LB.S8
X16 = None
from lib03 import X16 as X16_
X16 = X16_
def mass_matrix(m): return np.cos(m) * np.eye(16) - 1j * np.sin(m) * X16
def U_comb16(g, q, m, mass_on):
    U = np.zeros((16, 16), complex); U[:8, :8] = U_hand(g, q, LB.L); U[8:, 8:] = U_hand(g, q, LB.R)
    return (mass_matrix(m) @ U) if (mass_on and m != 0) else U
def day_op(gains, stepfun):
    n = stepfun(0, 0).shape[0]
    D = np.eye(n, dtype=complex)
    for t in range(30): D = stepfun(gains[t], t) @ D
    return D
def phases(D): return np.sort(np.angle(np.linalg.eigvals(D)))

def make(kind, q, kappa=0.0, m=0.0, mass_rule="every"):
    q = np.asarray(q, float); th = thetas(q, kappa)
    if kind == "E1": return lambda g, t: U_scat(g, th, False)
    if kind == "E2": return lambda g, t: U_scat(g, th, True)
    if kind == "C8": return lambda g, t: U_hand(g, q, LB.L)
    if kind == "C16":
        def f(g, t):
            on = True if mass_rule == "every" else (g != 0)
            return U_comb16(g, q, m, on)
        return f
    raise ValueError

# ---------- analytic first-order generators
def Th_scat(th): return np.diag(np.r_[th, -th]).astype(complex)
def Th_comb(q, G):
    K = sum(q[a] * G[a] for a in range(3)); Q = 0.5j * K
    Z = np.zeros((4, 4)); return np.block([[Q, Z], [Z, Q]])
def SS(M): return S8n @ M @ S8n
def H1_E2(A, B, q, kappa=0.0): Th = Th_scat(thetas(q, kappa)); return -A * Th + B * SS(Th)
def H1_E1(A, B, q, kappa=0.0): Th = Th_scat(thetas(q, kappa)); return A * Th + B * SS(Th)
def H1_C(A, B, q, G=None):
    Th = Th_comb(q, LB.L if G is None else G); return A * Th + B * SS(Th)

rows = []
for ri, o in enumerate(rings):
    g = ring_gains(o); A, Bc = AB(g)
    rows.append(dict(ring=ri, L=len(o), f=int(Fv[o[0]]), A=int(A), B=int(Bc), nbit=int(sum(1 for x in g if x != 0)), nempty=int(sum(1 for x in g if x == 0)),
                     gains=g[:len(o)] if len(o) < 30 else None,
                     kindsA=sorted(collections.Counter(kindA(i) for i in o).items()), kindsB=sorted(collections.Counter(clsB(i) for i in o).items())))
# gain sums sanity
assert all(AB(ring_gains(o))[0] + AB(ring_gains(o))[1] == -Fv[o[0]] for o in rings)

# ================= 1. eight links
say("\n== 1. eight links: S_8 = J/4 - 1 = -(reflection in the sum of the eight links)")
S8s = sp.Matrix(8, 8, lambda i, j: sp.Rational(1, 4) - (1 if i == j else 0))
N8 = sp.ones(8, 1)
# Gram of the eight links in the Lorentz-type form: <n_j,n_j>=0, <n_i,n_j>=-1, backward links -n_j: Gram = [[1-J, J-1],[J-1, 1-J]] (4x4 blocks)
Gb = sp.Matrix(4, 4, lambda i, j: 0 if i == j else -1)
# S8 is the orthogonal reflection (Euclidean) in 1_8 with sign: S8 = -(1 - 2 u u^T/|u|^2)... check
refl = sp.eye(8) - 2 * N8 * N8.T / 8
say("S_8 = -(1 - 2 u u^T/|u|^2) with u = (1,...,1) in the EUCLIDEAN basis of the eight link amplitudes (minus the reflection in the sum of the eight links):", sp.simplify(S8s + refl) == sp.zeros(8, 8),
    "; det S_8 =", S8s.det(), "; S_8^2 = 1:", S8s * S8s == sp.eye(8), "; eigenvalues", S8s.eigenvals())
# the four-link C of run 1844 is the restriction to the symmetric forward = backward sector
Cs = sp.Matrix(4, 4, lambda i, j: sp.Rational(1, 2) - (1 if i == j else 0))
u4 = sp.Matrix(sp.symbols('u1:5'))
say("S_8 (u,u) = (C u, C u) with C = J/2 - 1 (run 1844's coin):", sp.simplify(S8s * sp.Matrix.vstack(u4, u4) - sp.Matrix.vstack(Cs * u4, Cs * u4)) == sp.zeros(8, 1),
    "; on the antisymmetric sector (u,-u): S_8 = -1 exactly:", sp.simplify(S8s * sp.Matrix.vstack(u4, -u4) + sp.Matrix.vstack(u4, -u4)) == sp.zeros(8, 1))
# U0 squares
for nm, U0 in (("E1: S8", S8n), ("E2: Rev S8", Rev @ S8n)):
    say(f"  {nm}: U0^2 = 1:", np.allclose(U0 @ U0, np.eye(8)))
# symbolic first order and characteristic polynomials
A_, B_s, w = sp.symbols('A B w'); t1, t2, t3, t4 = sp.symbols('t1:5'); kap, qx, qy, qz = sp.symbols('kappa qx qy qz')
Th_s = sp.diag(t1, t2, t3, t4, -t1, -t2, -t3, -t4)
SsS = lambda M: S8s * M * S8s
tvec = Th_s * N8
chk = sp.simplify(SsS(Th_s) - (Th_s - (N8 * tvec.T + tvec * N8.T) / 4)) == sp.zeros(8, 8)
say("S Th S = Th - (1 t^T + t 1^T)/4  (t = Th 1):", chk, "; 1^T Th 1 = 0:", sp.simplify((N8.T * Th_s * N8)[0]) == 0)
sub_c = {t: kap + (sp.Matrix(sv_).T * sp.Matrix([qx, qy, qz]))[0] for t, sv_ in zip((t1, t2, t3, t4), ([1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]))}
sub_c = {t: kap + (sp.Matrix([sp.Rational(c, 2) for c in sv_]).T * sp.Matrix([qx, qy, qz]))[0] for t, sv_ in zip((t1, t2, t3, t4), ([1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]))}
def secular_charpoly(sgn):
    """H = sgn*A*Th + B*S Th S = d*Th - (B/4)(1 t^T + t 1^T), d = B + sgn*A, Th = diag(theta, -theta).
    Rank-2 (matrix determinant lemma), by hand: det(H - w) = prod_j (w^2 - d^2 u_j) * { [1 + (B d/2) S1]^2 - (B^2 w^2/4) S1 S0 },
    u_j = theta_j^2, S1 = sum_j u_j/(d^2 u_j - w^2), S0 = sum_j 1/(d^2 u_j - w^2)."""
    d = B_s + sgn * A_; u = [x ** 2 for x in (t1, t2, t3, t4)]
    S1 = sum(uj / (d ** 2 * uj - w ** 2) for uj in u); S0 = sum(1 / (d ** 2 * uj - w ** 2) for uj in u)
    pref = sp.prod([(w ** 2 - d ** 2 * uj) for uj in u])
    return pref, (1 - B_s * d / 2 * S1) ** 2 - B_s ** 2 * w ** 2 / 4 * S1 * S0
for nm, sgn in (("E2", -1), ("E1", +1)):
    pref, br = secular_charpoly(sgn)
    cp = pref * br
    vals = {t1: sp.Rational(1, 3), t2: sp.Rational(-2, 5), t3: sp.Rational(3, 7), t4: sp.Rational(1, 2), A_: sp.Rational(3, 2), B_s: sp.Rational(-5, 4)}
    Hn = (sgn * A_ * Th_s + B_s * SsS(Th_s)).subs(vals)
    dn = sp.expand((Hn - w * sp.eye(8)).det()); dc = sp.expand(sp.cancel(sp.together(cp.subs(vals))))
    say(f" {nm}: det(H1 - w) = prod_j (w^2 - d^2 u_j) {{[1 - (B d/2) S1]^2 - (B^2 w^2/4) S1 S0}}, d = B {'-' if sgn<0 else '+'} A, u_j = theta_j^2, S1 = sum u_j/(d^2 u_j - w^2), S0 = sum 1/(d^2 u_j - w^2); equals the 8x8 determinant at random rationals: {sp.simplify(dn - dc) == 0}")
    say(f"    d = 0 (A {'=' if sgn<0 else '= -'} B): w^6 (w^2 - B^2 sum_j u_j), sum_j u_j = |q|^2 + 4 kappa^2 (isotropic cone speed |B|); B = 0: four branches +-A theta_j (anisotropic).")
    d0 = sp.factor(sp.cancel(sp.together(cp.subs({A_: (B_s if sgn < 0 else -B_s)}))))
    say("    d = 0 symbolic check:", d0)
    RES[f'charpoly_{nm}'] = "prod(w^2-d^2 u_j) * ([1-(B d/2) S1]^2 - (B^2 w^2/4) S1 S0)"

# numeric per ring
def speeds_exact(kind, g, lam, kappa=0.0, **kw):
    out = {}
    for dn, d in dirs.items():
        ph = phases(day_op(g, make(kind, lam * d, kappa, **kw)))
        out[dn] = float(np.max(np.abs(ph)) / (LIGHT * lam))
    return out
def spec_analytic(H): return np.sort(np.linalg.eigvalsh(H))

say("\n-- eight-link rings: fraction of light's speed (max |omega_day| / (15 |q|)) along x, y, z, face diagonal f, body diagonal b; lam = 0.01 and 0.1")
tab1 = {}
for kind, Hf in (("E1", H1_E1), ("E2", H1_E2)):
    say(f"\n{kind}: ring L f A B nbit | D(0)=1 | first-order check (max |exact/lam - analytic| at lam=1e-4) | speeds lam=0.01: x y z f b | iso spread over 30 random directions (first order) | lam=0.1: x y z f b | non-zero branches at lam=0.01")
    rr = []
    for r in rows:
        g = ring_gains(rings[r['ring']])
        D0 = day_op(g, make(kind, [0, 0, 0]))
        d0ok = bool(np.allclose(D0, np.eye(8)))
        lam = 1e-4; d = dirs['b']
        pe = phases(day_op(g, make(kind, lam * d))) / lam; pa = spec_analytic(Hf(r['A'], r['B'], d * 1.0)) 
        err = float(np.max(np.abs(np.sort(pe) - pa)))
        s1 = speeds_exact(kind, g, 0.01); s2 = speeds_exact(kind, g, 0.1)
        ev = np.array([spec_analytic(Hf(r['A'], r['B'], v)) for v in rand_dirs])
        spread = float(np.max(ev.max(0) - ev.min(0)))
        nz = int(np.sum(np.abs(phases(day_op(g, make(kind, 0.01 * dirs['b'])))) > 1e-6))
        iso = (max(s1.values()) - min(s1.values())) < 1e-3 * max(1e-9, max(s1.values())) and spread < 1e-9
        rr.append(dict(ring=r['ring'], D0=d0ok, err=err, s1=s1, s2=s2, spread=spread, iso=bool(iso), nz=nz))
        say(f"  {r['ring']:>2} {r['L']:>2} {r['f']:>3} {r['A']:>4} {r['B']:>4} {r['nbit']:>2} | {d0ok} | {err:.1e} | " + " ".join(f"{s1[k]:.4f}" for k in "xyzfb") + f" | {spread:.1e} | " + " ".join(f"{s2[k]:.4f}" for k in "xyzfb") + f" | {nz}  iso={iso}")
    tab1[kind] = rr
RES['table_eight_links'] = tab1
for kind in ("E1", "E2"):
    isoR = [x['ring'] for x in tab1[kind] if x['iso']]
    moving = [x['ring'] for x in tab1[kind] if max(x['s1'].values()) > 1e-6]
    say(f"{kind}: first-order isotropic and moving rings:", isoR, "; moving rings:", len(moving), "; condition check: iso iff", "A = B" if kind == "E2" else "A = -B", "(for moving rings):",
        all((tab1[kind][r['ring']]['iso'] == ((r['A'] == r['B'] if kind == 'E2' else r['A'] == -r['B']) or (r['A'] == 0 and r['B'] == 0))) for r in rows))
# law for speed: fit against candidates (E2 iso rings, E1 iso rings)
def law(kind):
    out = []
    for r in rows:
        s = max(tab1[kind][r['ring']]['s1'].values())    # largest over directions
        s0 = tab1[kind][r['ring']]['s1']['x']
        out.append((r['ring'], r['L'], r['f'], r['A'], r['B'], s0, tab1[kind][r['ring']]['iso']))
    return out
say("\n-- speed law: fraction of light at lam = 0.01 along x versus candidates |A|/15 (A=B), |B|/15, |A-B|/30, |A+B|/30 = |f|/30, nbit/30")
for kind in ("E1", "E2"):
    for (ri, L_, f, A, Bc, s0, iso) in law(kind):
        if iso and s0 > 1e-9:
            say(f"  {kind} ring {ri}: iso speed {s0:.5f}; |A|/15={abs(A)/15:.5f} |B|/15={abs(Bc)/15:.5f} |f|/30={abs(f)/30:.5f} |A-B|/30={abs(A-Bc)/30:.5f}")
# kappa as momentum along T (E2, A = B rings): omega = |B| sqrt(|q|^2 + 4 kappa^2)?
say("\n-- kappa (momentum in the T direction) in E2 at A = B: first order omega = |B| sqrt(|q|^2 + 4 kappa^2) ?")
for ri in (4, ):
    pass
kap_chk = []
for r in rows:
    if r['A'] == r['B'] != 0:
        g = ring_gains(rings[r['ring']])
        for kp in (0.01, 0.02):
            lam = 0.01
            ph = phases(day_op(g, make("E2", lam * dirs['b'], kp)))
            pred = abs(r['B']) * np.sqrt(lam ** 2 + 4 * kp ** 2)
            kap_chk.append((r['ring'], kp, float(np.max(np.abs(ph))), float(pred)))
say("  (ring, kappa, exact max|omega|, |B| sqrt(q^2 + 4 kappa^2)):", kap_chk[:6])
RES['kappa_check'] = kap_chk
# second order anisotropy for isotropic E2 rings: lam = 0.3 / 0.1
say("\n-- second-order anisotropy, isotropic rings, E2: ratio body/axis of max|omega|/lam at lam = 0.01, 0.05, 0.1, 0.2 and (1/(lam)) deviation")
so = {}
for r in rows:
    if tab1["E2"][r['ring']]['iso'] and abs(r['A']) > 0:
        g = ring_gains(rings[r['ring']]); rec = []
        for lam in (0.01, 0.05, 0.1, 0.2):
            sx = max(abs(phases(day_op(g, make("E2", lam * dirs['x'])))))
            sb = max(abs(phases(day_op(g, make("E2", lam * dirs['b'])))))
            sf = max(abs(phases(day_op(g, make("E2", lam * dirs['f'])))))
            rec.append((lam, float(sb / sx), float(sf / sx), float(sx / (LIGHT * lam))))
        so[r['ring']] = rec
        say(f"  ring {r['ring']} (A=B={r['A']}): (lam, b/x, f/x, x speed fraction) {[(a, round(b, 6), round(c, 6), round(d, 6)) for a, b, c, d in rec]}")
RES['second_order_E2'] = so
# the fictitious all-ones ring: the scattering walk itself
g1 = [1] * 30
for lam in (0.01, 0.1):
    for dn in ("x", "b"):
        ph = phases(day_op(g1, make("E2", lam * dirs[dn])))
        # E2 scattering walk: cos omega = (1/4) sum cos(theta_j)
        th = thetas(lam * dirs[dn]); wexact = 30 * np.arccos(np.mean(np.cos(th)))
        say(f"  all-ones ring (A=B=15) E2: lam={lam} {dn}: max|ph| = {np.max(np.abs(ph)):.6f}; 30 arccos((1/4) sum cos theta_j) = {wexact:.6f}; ratio to 15 lam = {np.max(np.abs(ph))/(15*lam):.6f}")
# E1 all ones
ph = phases(day_op(g1, make("E1", 0.01 * dirs['x']))); say("  all-ones ring E1 (A = B = 15): max|ph|/(15 lam) along x:", np.max(np.abs(ph)) / 0.15, "; body:", np.max(np.abs(phases(day_op(g1, make('E1', 0.01 * dirs['b'])))))/0.15)

# ================= 4. the 26 roots
say("\n== 4. the rings with A = B = 0 (f = 0, odd): do they move? D - 1 over the Brillouin zone, E1, E2 and one-hand combined step")
zero_rings = [r['ring'] for r in rows if r['A'] == 0 and r['B'] == 0]
say("rings with (A,B) = (0,0):", zero_rings, "roots:", sum(rows[i]['L'] for i in zero_rings))
rzz = np.random.RandomState(3); zr = {}
for kind in ("E1", "E2", "C8"):
    for ri in zero_rings:
        g = ring_gains(rings[ri]); mx = 0; mx_small = 0
        for _ in range(40):
            q = rzz.uniform(-3, 3, 3); D = day_op(g, make(kind, q)); mx = max(mx, float(np.abs(D - np.eye(D.shape[0])).max()))
        for lam in (0.01, 0.1):
            D = day_op(g, make(kind, lam * dirs['b'])); zr[(kind, ri, lam)] = float(np.abs(phases(D)).max() / lam**2 if False else np.abs(phases(D)).max())
        zr[(kind, ri, 'BZ')] = mx
    say(f"  {kind}: max |D - 1| over 40 random momenta by ring:", {ri: round(zr[(kind, ri, 'BZ')], 4) for ri in zero_rings}, "; max|omega| at lam 0.01, 0.1 (ring first):",
        [(zr[(kind, zero_rings[0], 0.01)], zr[(kind, zero_rings[0], 0.1)])])
# exponent for the first zero ring in the combined step and E2
for kind in ("E2", "C8"):
    for ri in zero_rings[:3]:
        g = ring_gains(rings[ri]); a = np.abs(phases(day_op(g, make(kind, 0.02 * dirs['b'])))).max(); b_ = np.abs(phases(day_op(g, make(kind, 0.04 * dirs['b'])))).max()
        say(f"  {kind} ring {ri}: max omega at lam 0.02, 0.04: {a:.3e}, {b_:.3e}; exponent {np.log(b_/a)/np.log(2) if a>1e-14 else None}")
RES['zero_rings'] = {str(k): v for k, v in zr.items()}

# ================= 2. combined step, massless
say("\n== 2a. combined step, one hand (8 wires), m = 0: first order, per ring")
say("ring L f A B nbit | first-order check C8 (max |exact/lam - analytic|, lam=1e-4) | speeds lam=0.01 x y z f b (fraction of light) | iso spread (first order, 30 random dirs) | lam=0.1 x y z f b | other hand R same?")
tabC = []
for r in rows:
    g = ring_gains(rings[r['ring']]); d = dirs['b']; lam = 1e-4
    pe = np.sort(phases(day_op(g, make("C8", lam * d))) / lam); pa = spec_analytic(H1_C(r['A'], r['B'], d))
    err = float(np.max(np.abs(pe - pa)))
    s1 = speeds_exact("C8", g, 0.01); s2 = speeds_exact("C8", g, 0.1)
    ev = np.array([spec_analytic(H1_C(r['A'], r['B'], v)) for v in rand_dirs]); spread = float(np.max(ev.max(0) - ev.min(0)))
    # right hand
    gR = lambda lamv, dv: np.max(np.abs(phases(day_op(g, lambda gg, t: U_hand(gg, lamv * dv, LB.R))))) / (LIGHT * lamv)
    sR = {k: float(gR(0.01, dirs[k])) for k in "xb"}
    iso = (max(s1.values()) - min(s1.values())) < 1e-3 * max(1e-9, max(s1.values())) and spread < 1e-9
    tabC.append(dict(ring=r['ring'], err=err, s1=s1, s2=s2, spread=spread, iso=bool(iso), sR=sR))
    say(f"  {r['ring']:>2} {r['L']:>2} {r['f']:>3} {r['A']:>4} {r['B']:>4} {r['nbit']:>2} | {err:.1e} | " + " ".join(f"{s1[k]:.4f}" for k in "xyzfb") + f" | {spread:.1e} | " + " ".join(f"{s2[k]:.4f}" for k in "xyzfb") + f" | R: {sR['x']:.4f} {sR['b']:.4f}")
RES['table_C8'] = tabC
say("combined, first-order isotropic rings:", [x['ring'] for x in tabC if x['iso']], "; of those moving:", [x['ring'] for x in tabC if x['iso'] and max(x['s1'].values()) > 1e-6])
# branch law: sorted |eigenvalues| of the exact day at lam = 0.01 vs {|f|/30 x3, |A-B|/30 x1} (each +-)
lawres = []
for r in rows:
    g = ring_gains(rings[r['ring']]); lam = 0.002
    ph = np.sort(phases(day_op(g, make("C8", lam * dirs['b']))) / (LIGHT * lam))
    pred = np.sort(np.r_[[abs(r['f']) / 30.0] * 3, [-abs(r['f']) / 30.0] * 3, abs(r['A'] - r['B']) / 30.0, -abs(r['A'] - r['B']) / 30.0])
    lawres.append(float(np.max(np.abs(ph - pred))))
say("combined, one hand: eight branches = +- |A+B|/30 (x3), +- |A-B|/30 (x1) of light (A+B = -f); max residual over 23 rings (lam = 0.002, O(lam^2) corrections):", max(lawres))
RES['C8_branch_law_residual'] = lawres
# symbolic charpoly for the combined hand
say("\n-- exact charpoly of the combined first-order generator, one hand (left), 8x8 in kx ky kz, A, B")
Ls = [sp.Matrix(LB.L[a_].astype(int)) for a_ in range(3)]
def Hc_sym(kv):
    Qs = sp.I / 2 * (kv[0] * Ls[0] + kv[1] * Ls[1] + kv[2] * Ls[2]); Zs = sp.zeros(4, 4)
    Ths = sp.Matrix(sp.BlockMatrix([[Qs, Zs], [Zs, Qs]])); return A_ * Ths + B_s * S8s * Ths * S8s
cps = {}
for kv in ((3, 0, 0), (1, 2, 2), (2, 1, 2), (0, 0, 3), (1, 1, 1)):
    t0 = time.time(); cps[kv] = sp.factor(sp.expand((Hc_sym(kv) - w * sp.eye(8)).det(method='berkowitz')))
    say(f"  k = {kv}, |k|^2 = {sum(x*x for x in kv)}: det(H1 - w) =", cps[kv], f"({time.time()-t0:.1f}s)")
say("  charpolys of (3,0,0), (1,2,2), (2,1,2), (0,0,3) (same |k|^2 = 9) equal:", all(sp.simplify(cps[(3,0,0)] - cps[k]) == 0 for k in ((1,2,2),(2,1,2),(0,0,3))))
RES['charpoly_C8_k3'] = str(cps[(3, 0, 0)]); RES['charpoly_C8_k111'] = str(cps[(1, 1, 1)])
for lab, sub in (("A = B", {A_: B_s}), ("B = 0", {B_s: 0}), ("A = 0", {A_: 0}), ("A = -B", {A_: -B_s})):
    say(f"    |k|^2 = 9, {lab}:", sp.factor(cps[(3, 0, 0)].subs(sub)))


# ================= 2b. 26 roots in the combined step: second order
say("\n== 4b. rings with A = B = 0 in the combined step: omega = c * (second-order form)")
rz = np.random.RandomState(5)
for ri in zero_rings:
    g = ring_gains(rings[ri]); rat = []
    for _ in range(12):
        v = rz.randn(3); v /= np.linalg.norm(v); lam = 0.01
        om = np.max(np.abs(phases(day_op(g, make("C8", lam * v)))))
        pred = 3 * lam ** 2 * np.sqrt(v[0] ** 2 * v[1] ** 2 + v[1] ** 2 * v[2] ** 2 + v[2] ** 2 * v[0] ** 2)
        rat.append(om / pred)
    say(f"  ring {ri} (L={rows[ri]['L']}): max|omega|/(3 lam^2 sqrt(vx^2 vy^2 + vy^2 vz^2 + vz^2 vx^2)) over 12 random directions: min {min(rat):.5f} max {max(rat):.5f}")
    RES[f'zero_ring_{ri}_second_order_ratio'] = (min(rat), max(rat))

# ================= 2c. combined step, two hands, m = 0 and with the swap
say("\n== 2c. two hands (16 wires), mass swap every tick (and variant: only on bit ticks)")
def day16(g, q, m, rule): return day_op(g, make("C16", q, 0.0, m, rule))
def cand(phis, M):
    c = np.arccos(np.clip(np.cos(M) * np.cos(phis), -1, 1)); return np.r_[c, -c]
def dist_to(ph, cands):
    d = np.abs(np.exp(1j * ph)[:, None] - np.exp(1j * cands)[None, :]); return float(np.max(np.min(d, axis=1)))
mass_rows = []
for rule in ("every", "bit"):
    say(f"\n-- swap rule: {rule}")
    say("ring L f A B nbit | M/m (rest, exact) | c3=|f|/30 c1=|A-B|/30 | fitted c from the massive branches at |q| = 0.004 (m = 0.02): c3, c1 | shell residual cos w = cos M cos phi_ring (max over 16 bands) at m = 0.02: |q| = 0.004, 0.02, 0.05 ; m = 0.05 at 0.02 ; m = 0.01 at 0.02 | kinds A | kinds B")
    for r in rows:
        g = ring_gains(rings[r['ring']]); nb = r['nbit']
        Mfac = 30 if rule == "every" else nb
        # rest
        m = 0.02; D0 = day16(g, [0, 0, 0], m, rule); ph0 = phases(D0)
        Mrest = float(np.max(np.abs(ph0)) / m)
        okrest = bool(np.allclose(np.abs(ph0), Mfac * m, atol=1e-12))
        # fitted c from massive branches: positive phases above M (branches)
        lam = 0.004; ph = phases(day16(g, lam * dirs['b'], m, rule)); M = Mfac * m
        om = np.unique(np.round(np.abs(ph), 10)); cfit = sorted(set(round(float(np.arccos(np.clip(np.cos(o) / np.cos(M), -1, 1)) / (LIGHT * lam)), 4) for o in om if o > M + 1e-9 and o < np.pi - M - 1e-6))
        res = []
        for (mm, lam_) in ((0.02, 0.004), (0.02, 0.02), (0.02, 0.05), (0.05, 0.02), (0.01, 0.02)):
            Mm_ = Mfac * mm
            ph = phases(day16(g, lam_ * dirs['b'], mm, rule)); ph_free = phases(day16(g, lam_ * dirs['b'], 0.0, rule))
            res.append(dist_to(ph, cand(ph_free, Mm_)))
        row = dict(ring=r['ring'], rule=rule, M_over_m=Mrest, rest_ok=okrest, c3=abs(r['f']) / 30, c1=abs(r['A'] - r['B']) / 30, cfit=cfit, resid=res)
        mass_rows.append(row)
        say(f"  {r['ring']:>2} {r['L']:>2} {r['f']:>3} {r['A']:>4} {r['B']:>4} {nb:>2} | {Mrest:6.2f} {okrest} | {abs(r['f'])/30:.4f} {abs(r['A']-r['B'])/30:.4f} | {cfit} | " + " ".join(f"{x:.1e}" for x in res) + f" | {r['kindsA']} | {r['kindsB']}")
RES['mass_table'] = mass_rows
# is the residual scaling: m^2 or q^2?  ring 2 (mixed), ring 22 (light), ring 0
say("\n-- scaling of the shell residual (every-tick swap), direction b: rings 0, 2, 4, 22; residual versus m at |q| = 0.02 and versus |q| at m = 0.02")
scal = {}
for ri in (0, 2, 4, 8, 22):
    g = ring_gains(rings[ri]); out = []
    for mm, lam_ in ((0.005, 0.02), (0.01, 0.02), (0.02, 0.02), (0.04, 0.02), (0.02, 0.005), (0.02, 0.01), (0.02, 0.04)):
        ph = phases(day16(g, lam_ * dirs['b'], mm, "every")); ph_free = phases(day16(g, lam_ * dirs['b'], 0.0, "every"))
        out.append((mm, lam_, dist_to(ph, cand(ph_free, 30 * mm))))
    scal[ri] = out
    say(f"  ring {ri}: (m, |q|, residual) " + "; ".join(f"({a}, {b}, {c:.2e})" for a, b, c in out))
RES['residual_scaling'] = scal
# isotropy of the massive branches: two directions, same |q|: compare phases
iso_mass = {}
for ri in (0, 2, 22, 12):
    g = ring_gains(rings[ri]); a = phases(day16(g, 0.03 * dirs['x'], 0.02, "every")); b_ = phases(day16(g, 0.03 * dirs['b'], 0.02, "every")); c_ = phases(day16(g, 0.03 * dirs['f'], 0.02, "every"))
    iso_mass[ri] = (float(np.max(np.abs(a - b_))), float(np.max(np.abs(a - c_))))
say("\n-- massive day phases, x versus body versus face diagonal at |q| = 0.03, m = 0.02, max |difference| (ring: (x-b, x-f)):", {k: (f"{v[0]:.1e}", f"{v[1]:.1e}") for k, v in iso_mass.items()})
RES['iso_mass'] = iso_mass
# massless two hands: speeds and which hand
sp16 = []
for r in rows:
    g = ring_gains(rings[r['ring']]); ph = np.sort(phases(day16(g, 0.002 * dirs['b'], 0.0, "every")) / (LIGHT * 0.002))
    vals = sorted(set(round(abs(x), 4) for x in ph))
    sp16.append((r['ring'], vals))
say("\n-- massless two hands: distinct |omega|/(15 |q|) (b direction, |q| = 0.002):", sp16)
RES['massless16_speeds'] = sp16
# law candidates for the maximum speed
mx = []
for r in rows:
    smax = max(abs(r['f']), abs(r['A'] - r['B'])) / 30; mx.append(smax)
    cand_laws = dict(absf30=abs(r['f']) / 30, nbit30=r['nbit'] / 30, absAmB30=abs(r['A'] - r['B']) / 30, sumabs30=(abs(r['A']) + abs(r['B'])) / 30)
say("\n-- maximum branch speed (fraction of light) = max(|f|, |A-B|)/30; with A,B of opposite signs this is (|A|+|B|)/30; same signs: |A+B|/30 = |f|/30 and |A-B|/30 the smaller. Light (1.0) only for ring 22 (A,B) = (-15, 15):", [(r['ring'], round(x, 4)) for r, x in zip(rows, mx)])


# ================= 2d. degenerate perturbation at rest: which rings keep a shell
say("\n== 2d. mass swap every tick, first order in q at the rest levels -M, +M: Heff = V^dagger H1 V on the X = +1 / -1 eigenspaces (H1 = diag(H1_L, H1_R), the analytic first-order generator)")
Xe, Xv = np.linalg.eigh(X16.astype(complex)); Vp = Xv[:, Xe > 0]; Vm = Xv[:, Xe < 0]
heff = []
for r in rows:
    g = ring_gains(rings[r['ring']]); lam = 0.002; m = 0.02; M = 30 * m; d = dirs['b']
    H16 = np.zeros((16, 16), complex); H16[:8, :8] = H1_C(r['A'], r['B'], d, LB.L); H16[8:, 8:] = H1_C(r['A'], r['B'], d, LB.R)
    ep = np.linalg.eigvalsh(Vp.conj().T @ H16 @ Vp); em = np.linalg.eigvalsh(Vm.conj().T @ H16 @ Vm)
    pred = np.sort(np.r_[-M + lam * ep, M + lam * em]); act = phases(day16(g, lam * d, m, "every"))
    res1 = float(np.max(np.abs(np.sort(act) - pred)))
    nz = sorted(set(round(abs(x) / 15, 4) for x in np.r_[ep, em]))
    heff.append(dict(ring=r['ring'], res_first_order=res1, speeds=nz))
    say(f"  ring {r['ring']:>2} A={r['A']:>3} B={r['B']:>3}: Heff speeds (fraction of light, both levels) {nz}; |exact phases - (-+M + lam eig Heff)| max = {res1:.2e}  (lam^2 scale {lam**2:.1e}, M lam {M*lam:.1e})")
RES['heff'] = heff
say("  rings with Heff = 0 (the Lorentz-like shell, first order in q absent):", [h['ring'] for h in heff if max(h['speeds']) < 1e-9], "; rings with A = B:", [r['ring'] for r in rows if r['A'] == r['B']])
# second-order coefficient on A = B rings: omega - M versus q^2 and the shell prediction
say("\n-- A = B rings, one massive band: omega(q) against arccos(cos M cos(15 c |q|)) with c = |f|/30, M = 30 m: residuals at m = 0.02, |q| = 0.01, 0.03, 0.06, 0.1 (max over 16 bands, using only c = |f|/30, no fitting)")
for r in rows:
    if r['A'] != r['B'] or r['f'] == 0: continue
    g = ring_gains(rings[r['ring']]); out = []
    for lam_ in (0.01, 0.03, 0.06, 0.1):
        ph = phases(day16(g, lam_ * dirs['x'], 0.02, "every"))
        phi = 15 * abs(r['f']) / 30 * lam_ * 1.0
        ca = np.arccos(np.cos(0.6) * np.cos(np.array([0, 0, 0, 0, 0, 0, phi, phi])))      # not all bands: compare only the extreme band
        cand_ = np.r_[ca, -ca]
        top = ph[np.argmax(np.abs(ph) - 0)]    # largest |phase|
        out.append((lam_, float(np.min(np.abs(ph[np.abs(ph) > 0.6 + 1e-9][:1] - 0)) if False else 0)))
    # simpler: the largest positive band versus the shell
    out = []
    for lam_ in (0.01, 0.03, 0.06, 0.1):
        ph = phases(day16(g, lam_ * dirs['x'], 0.02, "every")); w1 = np.max(ph)
        pred = np.arccos(np.cos(0.6) * np.cos(15 * abs(r['f']) / 30 * lam_))
        out.append((lam_, float(w1), float(pred), float(w1 - pred)))
    say(f"  ring {r['ring']} (|f|/30 = {abs(r['f'])/30:.4f}): (|q|, omega_max, shell, diff) " + "; ".join(f"({a}, {b:.6f}, {c:.6f}, {d:.1e})" for a, b, c, d in out))
    RES[f'shell_ring_{r["ring"]}'] = out

json.dump(RES, open('<local-path>', 'w'), default=lambda o: o.tolist() if hasattr(o, 'tolist') else str(o), indent=1)
open('<local-path>', 'w').write("\n".join(OUT))
