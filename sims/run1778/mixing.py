"""Run 1778, parts A(i), A(ii) four copies, B, C.  mpmath at 30 digits; sympy for exact forms.

Measured mixing values typed FROM MEMORY: a GUIDE only, never fitted except where a one-parameter solve is
said explicitly (and then the other numbers are the test).
"""
import sys, json, itertools
import mpmath as mp
import sympy as sp
mp.mp.dps = 30
OUT = {}
def say(*a): print(*a); sys.stdout.flush()

# ---------------- guides (from memory)
G = dict(Vus=0.225, Vcb=0.041, Vub=0.0037, dCP=1.14, J=3.0e-5)
GL = dict(s12=0.31, s23=0.55, s13=0.022)

# ---------------- exact eigenvalue differences of the triangle
d, A = sp.symbols('delta A', real=True)
sig = [1 + A*sp.cos(d + 2*sp.pi*n/3) for n in range(3)]
diffs = {}
for m, n in [(0, 1), (0, 2), (2, 1)]:
    e = sp.simplify(sp.expand_trig(sig[m] - sig[n]))
    diffs[(m, n)] = e
# closed forms by the sum-to-product identity, checked numerically
closed = {(0, 1): sp.sqrt(3)*A*sp.sin(d + sp.pi/3), (0, 2): sp.sqrt(3)*A*sp.sin(d + 2*sp.pi/3),
          (2, 1): sp.sqrt(3)*A*sp.sin(d)}
for k, c in closed.items():
    for dv in (0.1, 2/9, 0.4783, -0.3):
        assert abs(float((sig[k[0]] - sig[k[1]] - c).subs({d: dv, A: 1.37}))) < 1e-12
say("exact: sigma_n = 1 + A cos(delta + 2 pi n/3);  sigma_0 - sigma_1 = sqrt3 A sin(delta + pi/3),"
    " sigma_0 - sigma_2 = sqrt3 A sin(delta + 2pi/3), sigma_2 - sigma_1 = sqrt3 A sin(delta)")
at = {str(k): float(c.subs({d: sp.Rational(2, 9), A: sp.sqrt(2)})) for k, c in closed.items()}
say("at delta = 2/9, A = sqrt2:", at)
OUT['diffs_2_9'] = at

# ---------------- matrices
I3 = mp.eye(3)
P = mp.matrix(3, 3)
for i in range(3): P[(i + 1) % 3, i] = 1          # P e_i = e_{i+1}: copy 1 -> 2 -> 3 -> 1
def M0(Aa, dd):
    u = mp.expjpi(dd/mp.pi)
    return I3 + (Aa/2)*(u*P + mp.conj(u)*P.T)
def dag(M): return M.transpose_conj()
def left_basis(M):
    """columns = left singular vectors, ascending in singular value (mass = singular value^2 ordering)."""
    H = M*dag(M)
    E, U = mp.eighe(H)
    idx = sorted(range(len(E)), key=lambda k: mp.re(E[k]))
    n = H.rows
    Us = mp.matrix(n, n); ev = []
    for c, k in enumerate(idx):
        ev.append(mp.sqrt(abs(mp.re(E[k]))))
        for r in range(n): Us[r, c] = U[r, k]
    return Us, ev
def mixing(Mu, Md):
    Uu, su = left_basis(Mu); Ud, sd = left_basis(Md)
    V = dag(Uu)*Ud
    a = lambda i, j: abs(V[i, j])
    J = mp.im(V[0, 1]*V[1, 2]*mp.conj(V[0, 2])*mp.conj(V[1, 1]))
    return dict(Vus=float(a(0, 1)), Vcb=float(a(1, 2)), Vub=float(a(0, 2)), J=float(J),
                Vud=float(a(0, 0)), Vtb=float(a(2, 2)), su=[float(x) for x in su], sd=[float(x) for x in sd]), V
def pmns(Me, Mn):
    Ue, se = left_basis(Me); Un, sn = left_basis(Mn)
    U = dag(Ue)*Un
    s13 = abs(U[0, 2])**2
    s12 = abs(U[0, 1])**2/(1 - s13) if s13 < 1 else mp.nan
    s23 = abs(U[1, 2])**2/(1 - s13) if s13 < 1 else mp.nan
    return dict(s12=float(s12), s23=float(s23), s13=float(s13), se=[float(x) for x in se], sn=[float(x) for x in sn])

# Fourier basis of the copies
w = mp.expjpi(mp.mpf(2)/3)
F = mp.matrix(3, 3)
for a in range(3):
    for n in range(3): F[a, n] = w**(a*n)/mp.sqrt(3)

# ---------------- P4: the conjugate phase for down
Mu = M0(mp.sqrt(2), mp.mpf(2)/9); Md = M0(mp.sqrt(2), -mp.mpf(2)/9)
r, V = mixing(Mu, Md)
say("\nP4 conjugate phase for down (delta -> -delta): |V| =", [[round(float(abs(V[i, j])), 12) for j in range(3)] for i in range(3)])
OUT['P4_conjugate'] = [[float(abs(V[i, j])) for j in range(3)] for i in range(3)]
r, V = mixing(Mu, Mu)
say("same form both sectors: |V| diag =", [float(abs(V[i, i])) for i in range(3)])

# ---------------- A(i): the inverse problem
def V_std(s12, s23, s13, dcp):
    c12, c23, c13 = [mp.sqrt(1 - s**2) for s in (s12, s23, s13)]
    e = mp.expjpi(dcp/mp.pi)
    V = mp.matrix([[c12*c13, s12*c13, s13*mp.conj(e)],
                   [-s12*c23 - c12*s23*s13*e, c12*c23 - s12*s23*s13*e, s23*c13],
                   [s12*s23 - c12*c23*s13*e, -c12*s23 - s12*c23*s13*e, c23*c13]])
    return V
Vt = V_std(mp.mpf(G['Vus']), mp.mpf(G['Vcb']), mp.mpf(G['Vub']), mp.mpf(G['dCP']))
say("\ntarget V (guide, from memory), J =", float(mp.im(Vt[0, 1]*Vt[1, 2]*mp.conj(Vt[0, 2])*mp.conj(Vt[1, 1]))))

QUARK = dict(u=(mp.sqrt(3.09), mp.mpf('0.0745')), d=(mp.sqrt(2.39), mp.mpf('0.110')))   # dossier fits (guide)
def required_X(Au, du, Ad, dd, label):
    Mu = M0(Au, du); Md0 = M0(Ad, dd)
    Uu, su = left_basis(Mu); Ud0, sd = left_basis(Md0)
    # Hermitian M_d with left eigenvectors Uu*Vt and the same eigenvalues (signed sigma) as M0_d
    E, Ux = mp.eighe(Md0); idx = sorted(range(3), key=lambda k: abs(E[k]))
    sig_d = [E[k] for k in idx]
    Ud = Uu*Vt
    # phase conventions of columns are free (rephasing); fix none: X depends on them only through
    # V's rephasing freedom, which leaves |V| and J alone; we use the standard parametrisation.
    Md = Ud*mp.diag(sig_d)*dag(Ud)
    X = Md - Md0
    # check
    r, Vc = mixing(Mu, Md)
    # Fourier picture of X relative to the up basis: Xf = Uu^dag X Uu
    Xf = dag(Uu)*X*Uu
    # copy-basis decomposition X = D0 + D1 P + D2 P^2
    Ds = []
    for k in range(3):
        Pk = P**k
        Dk = [X[(i + k) % 3, i] for i in range(3)]   # (P^k)_{i+k, i} = 1
        Ds.append(Dk)
    sv = mp.svd_c(X, compute_uv=False)
    nrm = mp.mnorm(X, 'f')/mp.mnorm(Md0, 'f')
    say(f"\n[{label}] required X = M_d - M0_d for the guide CKM (M_u unperturbed):")
    say("  check |V_us|, |V_cb|, |V_ub|, J =", r['Vus'], r['Vcb'], r['Vub'], r['J'])
    say("  sigma_u =", [float(x) for x in su], " sigma_d (signed) =", [float(x) for x in sig_d])
    say("  |X| in copy basis:\n", mp.nstr(mp.matrix([[abs(X[i, j]) for j in range(3)] for i in range(3)]), 4))
    say("  arg X (rad):\n", mp.nstr(mp.matrix([[mp.arg(X[i, j]) if abs(X[i, j]) > 1e-20 else 0 for j in range(3)] for i in range(3)]), 4))
    say("  singular values of X:", [float(s) for s in sv], " ||X||/||M0_d|| =", float(nrm))
    say("  |X| in the mass basis (rows/cols d, s, b):\n", mp.nstr(mp.matrix([[abs(Xf[i, j]) for j in range(3)] for i in range(3)]), 4))
    say("  decomposition X = D0 + D1 P + D2 P^2, |D_k| entries:",
        [[float(abs(x)) for x in Dk] for Dk in Ds])
    # first-order formula check: A_ij = Xf_ij/(s_j - s_i) vs V - 1
    A01 = Xf[0, 1]/(sig_d[1] - sig_d[0]); A12 = Xf[1, 2]/(sig_d[2] - sig_d[1]); A02 = Xf[0, 2]/(sig_d[2] - sig_d[0])
    say("  first-order |A_ds|, |A_sb|, |A_db| =", float(abs(A01)), float(abs(A12)), float(abs(A02)))
    return dict(label=label, X_abs=[[float(abs(X[i, j])) for j in range(3)] for i in range(3)],
                X_arg=[[float(mp.arg(X[i, j])) for j in range(3)] for i in range(3)],
                sv=[float(s) for s in sv], rel_norm=float(nrm),
                Xf_abs=[[float(abs(Xf[i, j])) for j in range(3)] for i in range(3)],
                D=[[float(abs(x)) for x in Dk] for Dk in Ds], sigma_d=[float(x) for x in sig_d])
OUT['A_required'] = [
    required_X(mp.sqrt(2), mp.mpf(2)/9, mp.sqrt(2), mp.mpf(2)/9, "both sectors Koide (sqrt2, 2/9)"),
    required_X(*QUARK['u'], *QUARK['d'], "quark fits: up (sqrt3.09, 0.0745), down (sqrt2.39, 0.110)")]

# P5: copy-diagonal perturbation: ratios of first-order angles
for Aa, dd, lab in [(mp.sqrt(2), mp.mpf(2)/9, "Koide 2/9"), (*QUARK['d'], "down fit")]:
    E, _ = mp.eighe(M0(Aa, dd)); s = sorted([E[k] for k in range(3)], key=abs)
    say(f"\nP5 [{lab}] sigma (mass order) =", [float(x) for x in s],
        " 1/Delta ratios (ds : sb : db) normalised to ds:",
        [1.0, float((s[1] - s[0])/(s[2] - s[1])), float((s[1] - s[0])/(s[2] - s[0]))])
    # numeric: M + eps*diag(1, 0, 0) with eps small
    for k in range(3):
        D = mp.matrix(3, 3); D[k, k] = mp.mpf('0.01')
        r, _ = mixing(M0(Aa, dd), M0(Aa, dd) + D)
        say(f"   eps=0.01 on copy {k+1}: |V_us|, |V_cb|, |V_ub| =", round(r['Vus'], 6), round(r['Vcb'], 6), round(r['Vub'], 6),
            " ratio Vub/Vus =", round(r['Vub']/r['Vus'], 4), " J =", r['J'])

# ---------------- A(ii): the fourth copy, coupled equally: Schur complement
c, m4 = sp.symbols('c m4', nonzero=True)
u_ = sp.symbols('u')
Ps = sp.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
M0s = sp.eye(3) + sp.MatrixSymbol('a', 1, 1)[0, 0]*Ps + sp.MatrixSymbol('b', 1, 1)[0, 0]*Ps.T
ones = sp.Matrix([1, 1, 1])
Meff = M0s - (c**2/m4)*ones*ones.T
comm = sp.simplify(Meff*Ps - Ps*Meff)
say("\nA(ii) equal coupling of the fourth: M_eff = M0 - (c^2/m4) J; [M_eff, P] =", comm, " (zero: circulant, V = 1)")
OUT['fourth_equal_commutes'] = (comm == sp.zeros(3, 3))

# ---------------- B: frames-a-day constructions
def coxeter_lambda(n):
    x = sp.symbols('x')
    poly = sp.cancel((x**(n - 2)*(x**3 - x - 1) + x**3 + x**2 - 1)/(x - 1))
    rts = [r for r in sp.Poly(poly, x).nroots(n=40) if abs(sp.im(r)) < 1e-30]
    return max(sp.re(r) for r in rts)
lam = {n: mp.mpf(str(coxeter_lambda(n))) for n in (10, 12, 13)}
rho = mp.findroot(lambda x: x**3 - x - 1, 1.3)
qq = 4
def beta(n):
    a = mp.log(lam[n]); q = n - 8
    return mp.sqrt((q*mp.tanh(a/2)/mp.tanh(q*a/2) - 1)/(q - 1))
EPS = {'1/lambda10': 1/lam[10], '1/lambda12': 1/lam[12], '1/lambda13': 1/lam[13], '1/rho': 1/rho,
       'beta12': beta(12), 'rho^-7/2': rho**(-mp.mpf(7)/2), '1/30': mp.mpf(1)/30, '1/120': mp.mpf(1)/120,
       '2/9 (below E8; added)': mp.mpf(2)/9}
say("\ncandidate small numbers:", {k: float(v) for k, v in EPS.items()})
OUT['eps'] = {k: float(v) for k, v in EPS.items()}

def frames(Ku, Kd, g):
    """g = frames of copies 1..4 relative to copy 1 (g[0] = 0)."""
    Fu = [[Ku + g[i] + g[j] for j in range(4)] for i in range(4)]
    Fd = [[Kd + g[i] + g[j] for j in range(4)] for i in range(4)]
    Gd = [[abs(g[i] - g[j]) for j in range(4)] for i in range(4)]
    return Fu, Fd, Gd

def build(kind, M0x, Fx, Gd, eps):
    M = M0x.copy()
    if kind == 'C1 add off-diag eps^|F|':
        for i in range(3):
            for j in range(3):
                if i != j: M[i, j] += eps**abs(Fx[i][j])
    elif kind == 'C2 add all eps^|F|':
        for i in range(3):
            for j in range(3): M[i, j] += eps**abs(Fx[i][j])
    elif kind == 'C3 dress hops by eps^|F|':
        for i in range(3):
            for j in range(3):
                if i != j: M[i, j] *= eps**abs(Fx[i][j])
    elif kind == 'C5 via fourth: M0 - w w^T, w_i = eps^|F(i,4)|':
        wv = mp.matrix([eps**abs(Fx[i][3]) for i in range(3)])
        M = M - wv*wv.T
    elif kind == 'C4 add off-diag eps^|g_i-g_j| (member-blind)':
        for i in range(3):
            for j in range(3):
                if i != j: M[i, j] += eps**Gd[i][j]
    elif kind == 'C6 via fourth, member-blind: w_i = eps^|g_i-g_4|':
        wv = mp.matrix([eps**Gd[i][3] for i in range(3)])
        M = M - wv*wv.T
    return M
SECTOR_KINDS = ['C1 add off-diag eps^|F|', 'C2 add all eps^|F|', 'C3 dress hops by eps^|F|',
                'C5 via fourth: M0 - w w^T, w_i = eps^|F(i,4)|']
BLIND_KINDS = ['C4 add off-diag eps^|g_i-g_j| (member-blind)', 'C6 via fourth, member-blind: w_i = eps^|g_i-g_4|']
BASES = {'Koide both (sqrt2, 2/9)': (M0(mp.sqrt(2), mp.mpf(2)/9), M0(mp.sqrt(2), mp.mpf(2)/9)),
         'quark fits': (M0(*QUARK['u']), M0(*QUARK['d']))}

def run_all(Ku, Kd, g, verbose=True):
    Fu, Fd, Gd = frames(Ku, Kd, g)
    res = []
    for bname, (Mu0, Md0) in BASES.items():
        kinds = SECTOR_KINDS + (BLIND_KINDS if bname == 'quark fits' else [])
        for kind in kinds:
            for ename, eps in EPS.items():
                Mu = build(kind, Mu0, Fu, Gd, eps); Md = build(kind, Md0, Fd, Gd, eps)
                r, _ = mixing(Mu, Md)
                res.append(dict(base=bname, kind=kind, eps=ename, **{k: r[k] for k in ('Vus', 'Vcb', 'Vub', 'J')},
                                su=r['su'], sd=r['sd']))
    return res

# primary orientation: b = Tvec (run 1775): g = (0,-1,-2,-3), K_u = 2, K_d = 4
g0 = (0, -1, -2, -3); Ku0, Kd0 = 2, 4
Fu, Fd, Gd = frames(Ku0, Kd0, g0)
say("\nprimary (b = Tvec): F_u =", Fu, "\n  F_d =", Fd, "\n  |g_i - g_j| =", Gd)
res = run_all(Ku0, Kd0, g0)
say("\nB, primary orientation, all constructions x all eps (|V_us|, |V_cb|, |V_ub|, J):")
for r in res:
    hit = (abs(r['Vus'] - .225) < .05 and abs(r['Vcb'] - .041) < .02 and abs(r['Vub'] - .0037) < .003)
    say(f"  {r['base'][:12]:12s} | {r['kind'][:44]:44s} | {r['eps'][:12]:12s} | {r['Vus']:.4f} {r['Vcb']:.4f} {r['Vub']:.5f} {r['J']:+.2e}"
        + ("  <== near all three" if hit else ""))
OUT['B_primary'] = res

# one-parameter solve: eps such that |V_us| = 0.225, then read V_cb, V_ub
say("\nB reverse: solve eps for |V_us| = 0.225 (eps scanned on (0.001, 0.999)), read the other two:")
rev = []
for bname, (Mu0, Md0) in BASES.items():
    kinds = SECTOR_KINDS + (BLIND_KINDS if bname == 'quark fits' else [])
    for kind in kinds:
        def vus(e):
            r, _ = mixing(build(kind, Mu0, Fu, Gd, e), build(kind, Md0, Fd, Gd, e)); return r['Vus'] - 0.225
        grid = [mp.mpf(k)/200 for k in range(1, 200)]
        vals = [vus(e) for e in grid]
        sols = []
        for k in range(len(grid) - 1):
            if vals[k] == 0 or vals[k]*vals[k + 1] < 0:
                try:
                    sols.append(mp.findroot(vus, (grid[k], grid[k + 1]), solver='bisect' if False else 'anderson'))
                except Exception:
                    sols.append((grid[k] + grid[k + 1])/2)
        if not sols:
            say(f"  {bname[:12]:12s} | {kind[:44]:44s} | no eps in (0,1) gives 0.225 (range {min(vals)+.225:.3f}..{max(vals)+.225:.3f})")
            rev.append(dict(base=bname, kind=kind, sols=[], range=[float(min(vals) + .225), float(max(vals) + .225)]))
            continue
        for e in sols:
            r, _ = mixing(build(kind, Mu0, Fu, Gd, e), build(kind, Md0, Fd, Gd, e))
            near = sorted(EPS.items(), key=lambda kv: abs(kv[1] - e))[:3]
            say(f"  {bname[:12]:12s} | {kind[:44]:44s} | eps = {float(e):.5f}: V_cb = {r['Vcb']:.4f}, V_ub = {r['Vub']:.5f}, J = {r['J']:+.2e};"
                f" nearest: " + ", ".join(f"{k} ({float(v - e):+.4f})" for k, v in near))
            rev.append(dict(base=bname, kind=kind, eps=float(e), Vcb=r['Vcb'], Vub=r['Vub'], J=r['J'],
                            nearest=[(k, float(v - e)) for k, v in near]))
OUT['B_reverse'] = rev

# all 48 (K_u, K_d, g) combinations over the 256 orientations: count near-hits
S = json.load(open('<local-path>'))
combos = S['K_g_combos']
nh = 0; tot = 0; best = []
for Ku, Kd, gg in combos:
    g = (0,) + tuple(gg)
    rr = run_all(Ku[0], Kd[0], g)
    for r in rr:
        tot += 1
        score = abs(mp.log(r['Vus']/.225)) + abs(mp.log(max(r['Vcb'], 1e-12)/.041)) + abs(mp.log(max(r['Vub'], 1e-12)/.0037))
        best.append((float(score), Ku[0], Kd[0], g, r['base'], r['kind'], r['eps'], r['Vus'], r['Vcb'], r['Vub'], r['J']))
best.sort()
say(f"\nall 48 orientation combos x constructions x eps = {tot} evaluations; best ten by summed |log ratio|:")
for b in best[:10]: say("  ", b)
OUT['B_all_best10'] = best[:10]; OUT['B_all_total'] = tot

# ---------------- C: leptons, same construction
NU = (mp.sqrt(2), mp.mpf('0.4783'))   # dossier: normal-order fit with one sigma negative (guide)
say("\nC leptons: M0_e = Koide (sqrt2, 2/9) with K_e = K_d; M0_nu = (sqrt2, 0.4783) or Koide 2/9, with K_nu = K_u")
lep = []
for nuname, Mn0 in [('nu fit 0.4783', M0(*NU)), ('nu Koide 2/9', M0(mp.sqrt(2), mp.mpf(2)/9))]:
    Me0 = M0(mp.sqrt(2), mp.mpf(2)/9)
    for kind in SECTOR_KINDS:
        for ename, eps in EPS.items():
            r = pmns(build(kind, Me0, Fd, Gd, eps), build(kind, Mn0, Fu, Gd, eps))
            lep.append(dict(nu=nuname, kind=kind, eps=ename, **r))
            say(f"  {nuname:13s} | {kind[:44]:44s} | {ename[:12]:12s} | s12^2 {r['s12']:.3f}  s23^2 {r['s23']:.3f}  s13^2 {r['s13']:.4f}")
    # unperturbed
    r = pmns(Me0, Mn0); say(f"  {nuname}: unperturbed s^2 =", r['s12'], r['s23'], r['s13'])
OUT['C'] = lep
json.dump(OUT, open('<local-path>', 'w'), indent=1, default=str)
