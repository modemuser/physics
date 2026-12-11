"""Run 1320: the palindromic step (thirds in one order, then the other) against the map's walk.
One round. Seed 1320 is used only for the spinor of the packets.
Conventions: quaternion as 2x2 complex (SU(2)), the map's DiracWalk.weyl = qx qy qz (z acts first), weylMirror = qz qy qx.
Old walk: every tick step(a, weyl p). Palindromic: tick 1 step(a, weyl p), tick 2 step(a, weylMirror p).
E is per tick: E = E2/2 for the two-tick matrix with phases +-E2."""
import json, itertools
import numpy as np

rng = np.random.default_rng(1320)
OUT = {}


def Q(a, b, c, d):
    return np.array([[a + 1j * b, c + 1j * d], [-c + 1j * d, a - 1j * b]])


def qx(p): return Q(np.cos(p), -np.sin(p), 0, 0)
def qy(p): return Q(np.cos(p), 0, -np.sin(p), 0)
def qz(p): return Q(np.cos(p), 0, 0, -np.sin(p))
def W(p): return qx(p[0]) @ qy(p[1]) @ qz(p[2])
def Wm(p): return qz(p[2]) @ qy(p[1]) @ qx(p[0])


def st(a, w):
    ws = w.conj().T
    return np.block([[np.cos(a) * w, -np.sin(a) * ws], [np.sin(a) * w, np.cos(a) * ws]])


def phases(U):
    return np.sort(np.abs(np.angle(np.linalg.eigvals(U))))


def U_old(p, mu=0.0, th=0.0):
    return st(mu - th, W(p)) @ st(mu + th, W(p))


def U_pal(p, mu=0.0, th=0.0):
    return st(mu - th, Wm(p)) @ st(mu + th, W(p))


# ---- closed forms (R1 proven in Lean pal_re; R2 closed form by sympy, checked below) ----
def ccc(p): return np.cos(p[0]) * np.cos(p[1]) * np.cos(p[2])
def sss(p): return np.sin(p[0]) * np.sin(p[1]) * np.sin(p[2])
def r_old(p): return ccc(p) + sss(p)
def R1(p): return np.cos(2 * p[0]) * np.cos(2 * p[1]) * np.cos(2 * p[2])


def R2(p):
    x, y, z = p
    return ((np.cos(2 * x) + np.cos(2 * y) + np.cos(2 * z)) / 2
            - (np.cos(-2 * x + 2 * y + 2 * z) + np.cos(2 * x - 2 * y + 2 * z)
               + np.cos(2 * x + 2 * y - 2 * z) + np.cos(2 * x + 2 * y + 2 * z)) / 8)


def E_old(p, mu=0.0):
    r = r_old(p)
    s2 = np.sin(mu) ** 2 * r ** 2 + (1 - r ** 2)           # theta = 0
    return np.arcsin(np.sqrt(np.clip(s2, 0, 1)))


def E_pal(p, mu=0.0):
    D1 = (1 - R1(p)) / 2
    D2 = (1 - R2(p)) / 2
    s2 = np.sin(mu) ** 2 + np.cos(mu) ** 2 * D1 - np.sin(mu) ** 2 * D2
    return np.arcsin(np.sqrt(np.clip(s2, 0, 1)))


def E_field(p):
    return np.arccos(ccc(p))


def grad(f, p, h=1e-6):
    p = np.array(p, float)
    g = np.zeros(3)
    for i in range(3):
        e = np.zeros(3); e[i] = h
        g[i] = (f(p + e) - f(p - e)) / (2 * h)
    return g


# ---------------- 0. check the closed forms against matrix eigenphases ----------------
chk = []
for p in [(0.2, 0.2, 0.2), (0.2, 0.1, -0.15), (0.7, -0.4, 0.3), (1.1, 0.5, -0.9)]:
    for mu in (0.0, 0.3):
        p = np.array(p)
        eo = phases(U_old(p, mu)) / 2
        ep = phases(U_pal(p, mu)) / 2
        chk.append(dict(p=list(p), mu=mu, old_matrix=float(eo[0]), old_formula=float(E_old(p, mu)),
                        pal_matrix=float(ep[0]), pal_formula=float(E_pal(p, mu)),
                        pal_degenerate=bool(np.allclose(ep, ep[0], atol=1e-9)),
                        old_degenerate=bool(np.allclose(eo, eo[0], atol=1e-9))))
OUT['check_formulas'] = chk
print('check formulas: max |matrix - formula| old', max(abs(c['old_matrix'] - c['old_formula']) for c in chk),
      'pal', max(abs(c['pal_matrix'] - c['pal_formula']) for c in chk),
      'all pal degenerate', all(c['pal_degenerate'] for c in chk))

# ---------------- 1. table: E along directions ----------------
dirs = {'axis': np.array([1., 0, 0]), 'face': np.array([1., 1, 0]) / np.sqrt(2),
        'body+': np.array([1., 1, 1]) / np.sqrt(3), 'body-': -np.array([1., 1, 1]) / np.sqrt(3),
        'body2': np.array([1., 1, -1]) / np.sqrt(3)}
rows = []
print('\n k   dir     mu | E_old  E_pal  E_field | E^2 exps: old / pal / field   | v_old  v_pal  v_field')
for k in (0.05, 0.1, 0.2, 0.4):
    for name, d in dirs.items():
        p = k * d
        x, y, z = p
        Q4 = x * x * y * y + x * x * z * z + y * y * z * z
        for mu in (0.0, 0.3):
            eo, ep, ef = float(E_old(p, mu)), float(E_pal(p, mu)), float(E_field(p))
            row = dict(k=k, dir=name, mu=mu, E_old=eo, E_pal=ep, E_field=ef)
            if mu == 0:
                row['old_exp'] = k * k - 2 * x * y * z - Q4 / 3
                row['pal_exp'] = k * k - 4 * Q4 / 3
                row['field_exp'] = k * k - Q4 / 3
                row['E2_old_minus_exp_over_k4'] = (eo ** 2 - row['old_exp']) / k ** 4
                row['E2_pal_minus_exp_over_k6'] = (ep ** 2 - row['pal_exp']) / k ** 6
            go, gp, gf = grad(lambda q: E_old(q, mu), p), grad(lambda q: E_pal(q, mu), p), grad(E_field, p)
            row['speed_old'] = float(np.linalg.norm(go)); row['speed_pal'] = float(np.linalg.norm(gp))
            row['speed_field'] = float(np.linalg.norm(gf))
            # sideways part: component of grad perpendicular to p
            def side(g):
                par = g @ d
                return float(np.linalg.norm(g - par * d))
            row['side_old'] = side(go); row['side_pal'] = side(gp)
            rows.append(row)
            if mu == 0:
                print(f"{k:5.2f} {name:6s} {mu:3.1f} | {eo:.6f} {ep:.6f} {ef:.6f} | "
                      f"{row['E2_old_minus_exp_over_k4']:+.4f}(k4) {row['E2_pal_minus_exp_over_k6']:+.4f}(k6) | "
                      f"{row['speed_old']:.5f} {row['speed_pal']:.5f} {row['speed_field']:.5f}  side {row['side_old']:.5f} {row['side_pal']:.1e}")
OUT['table'] = rows

# difference of speeds along +- body diagonal
dd = []
for k in (0.05, 0.1, 0.2, 0.4):
    a = [r for r in rows if r['k'] == k and r['dir'] == 'body+' and r['mu'] == 0][0]
    b = [r for r in rows if r['k'] == k and r['dir'] == 'body-' and r['mu'] == 0][0]
    dd.append(dict(k=k, old_diff=a['speed_old'] - b['speed_old'], old_diff_over_k=(a['speed_old'] - b['speed_old']) / k,
                   pal_diff=a['speed_pal'] - b['speed_pal'], pal_speed_1_minus=(1 - a['speed_pal']) / k ** 2))
OUT['body_diagonal_speed_difference'] = dd
print('\nbody diagonal +/- speed difference:'); [print(d) for d in dd]

# ---------------- 2. zeros of E in the cube ----------------
g = np.arange(8) * np.pi / 4
cnt = dict(old_E0=0, old_Epi=0, pal_E0=0, pal_Epi=0, pal_E2_0_from_old_E0_or_pi=0)
pts_old, pts_pal = [], []
for p in itertools.product(range(8), repeat=3):
    q = np.array(p) * np.pi / 4
    r = r_old(q); R = R1(q)
    if abs(r - 1) < 1e-9: cnt['old_E0'] += 1; pts_old.append(p)
    if abs(r + 1) < 1e-9: cnt['old_Epi'] += 1
    if abs(R - 1) < 1e-9: cnt['pal_E0'] += 1; pts_pal.append(p)
    if abs(R + 1) < 1e-9: cnt['pal_Epi'] += 1
OUT['zeros_on_eighth_turn_grid'] = cnt
print('\nzeros on the grid of eighth turns (only quarter turns can be zeros; checked)', cnt)
# fine check that no zero lies off the eighth-turn grid: scan a 48-point grid of the cube for |r|=1 / |R|=1
n = 48
t = np.arange(n) * 2 * np.pi / n
X, Y, Zg = np.meshgrid(t, t, t, indexing='ij')
rr = np.cos(X) * np.cos(Y) * np.cos(Zg) + np.sin(X) * np.sin(Y) * np.sin(Zg)
RR = np.cos(2 * X) * np.cos(2 * Y) * np.cos(2 * Zg)
OUT['zeros_scan48'] = dict(old_r_eq_1=int((np.abs(rr - 1) < 1e-9).sum()), old_r_eq_m1=int((np.abs(rr + 1) < 1e-9).sum()),
                           pal_R_eq_1=int((np.abs(RR - 1) < 1e-9).sum()), pal_R_eq_m1=int((np.abs(RR + 1) < 1e-9).sum()))
print('zeros on 48^3 scan', OUT['zeros_scan48'])
# classes modulo the reciprocal net of the body-centred net (shifts of pi in two coordinates)
def classes(pts):
    seen = set(); c = 0
    for p in pts:
        if p in seen: continue
        c += 1
        for s in [(0, 0, 0), (4, 4, 0), (4, 0, 4), (0, 4, 4)]:
            seen.add(tuple((p[i] + s[i]) % 8 for i in range(3)))
    return c
OUT['classes_mod_bcc'] = dict(old_E0=classes(pts_old), pal_E0=classes(pts_pal))
# modulo pi in each axis (the two-tick palindromic map has that period)
def classes_pi(pts):
    return len({tuple(c % 4 for c in p) for p in pts})
OUT['classes_mod_pi_each_axis'] = dict(old_E0=classes_pi(pts_old), pal_E0=classes_pi(pts_pal))
print('classes mod bcc dual', OUT['classes_mod_bcc'], ' mod pi each axis', OUT['classes_mod_pi_each_axis'])
print('old doubler (pi/2)^3: r =', r_old(np.array([np.pi / 2] * 3)).round(12), ' R1 =', R1(np.array([np.pi / 2] * 3)).round(12),
      '; (pi/2,pi/2,0): r =', r_old(np.array([np.pi / 2, np.pi / 2, 0])).round(12), ' R1 =', R1(np.array([np.pi / 2, np.pi / 2, 0])).round(12))

# ---------------- 3. theta != 0: does the palindromic step keep degenerate phases? ----------------
th_rows = []
for p in [(0.2, 0.2, 0.2), (0.2, 0.1, -0.15), (0.1, 0.1, 0.1), (0.4, 0.3, 0.2)]:
    p = np.array(p)
    for mu, th in [(0.3, 0.0), (0.3, 0.1), (0.3, 0.2)]:
        eo = phases(U_old(p, mu, th)) / 2; ep = phases(U_pal(p, mu, th)) / 2
        S = U_pal(p, mu, th) + U_pal(p, mu, th).conj().T
        th_rows.append(dict(p=list(p), mu=mu, theta=th, E_old=[float(v) for v in eo[::2]], E_pal=[float(v) for v in ep[::2]],
                            pal_split=float(ep[3] - ep[0]), offdiag_of_U_plus_Uinv=float(np.abs(S - np.diag(np.diag(S))).max())))
OUT['theta_split'] = th_rows
print('\ntheta != 0, palindromic split of the two bands (max-min of |E|):')
for r in th_rows: print(r['p'], r['mu'], r['theta'], 'old', np.round(r['E_old'], 5), 'pal', np.round(r['E_pal'], 5), 'offdiag', f"{r['offdiag_of_U_plus_Uinv']:.2e}")

# ---------------- 4. packets on a 64^3 net ----------------
L = 80
sx, sy, sz = np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.array([[1, 0], [0, -1]], complex)
S = {0: -sz, 1: -sy, 2: -sx}
I2 = np.eye(2)


def mv(psi, a):      # weylMove third along axis a (hand 1): P- psi(n-e) + P+ psi(n+e)
    Pm, Pp = (I2 - S[a]) / 2, (I2 + S[a]) / 2
    return np.roll(psi, 1, axis=a) @ Pm.T + np.roll(psi, -1, axis=a) @ Pp.T


def mvi(psi, a):     # hand 2: moveInv: P+ psi(n-e) + P- psi(n+e)
    Pm, Pp = (I2 - S[a]) / 2, (I2 + S[a]) / 2
    return np.roll(psi, 1, axis=a) @ Pp.T + np.roll(psi, -1, axis=a) @ Pm.T


def weylMove(psi): return mv(mv(mv(psi, 2), 1), 0)            # z first, then y, then x
def weylInv(psi): return mvi(mvi(mvi(psi, 0), 1), 2)
def mirrorMove(psi): return mv(mv(mv(psi, 0), 1), 2)          # x first
def mirrorInv(psi): return mvi(mvi(mvi(psi, 2), 1), 0)


def tick(A, B, a, mirror):
    M1 = mirrorMove(A) if mirror else weylMove(A)
    M2 = mirrorInv(B) if mirror else weylInv(B)
    return np.cos(a) * M1 - np.sin(a) * M2, np.sin(a) * M1 + np.cos(a) * M2


# check lattice against the matrices on a plane wave
p = np.array([0.37, -0.21, 0.12]); n = np.stack(np.meshgrid(*[np.arange(L)] * 3, indexing='ij'), -1)
chi = rng.normal(size=4) + 1j * rng.normal(size=4)
pwv = np.exp(1j * (n @ p))[..., None]
A, B = pwv * chi[:2], pwv * chi[2:]
for mirror, Wf in [(False, W), (True, Wm)]:
    A2, B2 = tick(A, B, 0.3, mirror)
    got = np.concatenate([A2[3, 5, 7] / pwv[3, 5, 7], B2[3, 5, 7] / pwv[3, 5, 7]])
    want = st(0.3, Wf(p)) @ chi
    OUT.setdefault('lattice_vs_matrix', {})['mirror' if mirror else 'old'] = float(np.abs(got - want).max())
print('\nlattice tick against matrix at a plane wave: max diff', OUT['lattice_vs_matrix'])

# k-grid
kk = 2 * np.pi * np.fft.fftfreq(L)
KX, KY, KZ = np.meshgrid(kk, kk, kk, indexing='ij')
Kp = np.stack([KX, KY, KZ], -1).reshape(-1, 3)


def two_tick_batch(mu, mirror2):
    """Batch of two-tick matrices (N,4,4) at all k, built from the matrices via einsum on quaternion SU(2) forms."""
    N = Kp.shape[0]
    c, s = np.cos(Kp), np.sin(Kp)

    def qa(cc, ss, axis):
        M = np.zeros((N, 2, 2), complex)
        M[:, 0, 0] = cc; M[:, 1, 1] = cc
        if axis == 0:   # cos - sin * Q(0,1,0,0), Q(0,1,0,0)=diag(i,-i)
            M[:, 0, 0] = cc - 1j * ss; M[:, 1, 1] = cc + 1j * ss
        elif axis == 1:  # Q(0,0,1,0)=[[0,1],[-1,0]]
            M[:, 0, 1] = -ss; M[:, 1, 0] = ss
        else:            # Q(0,0,0,1)=[[0,i],[i,0]]
            M[:, 0, 1] = -1j * ss; M[:, 1, 0] = -1j * ss
        return M
    Qx, Qy, Qz = qa(c[:, 0], s[:, 0], 0), qa(c[:, 1], s[:, 1], 1), qa(c[:, 2], s[:, 2], 2)
    Wd = Qx @ Qy @ Qz
    Wmd = Qz @ Qy @ Qx

    def stb(a, w):
        ws = np.conj(np.swapaxes(w, 1, 2))
        top = np.concatenate([np.cos(a) * w, -np.sin(a) * ws], axis=2)
        bot = np.concatenate([np.sin(a) * w, np.cos(a) * ws], axis=2)
        return np.concatenate([top, bot], axis=1)
    first = stb(mu, Wd)
    second = stb(mu, Wmd if mirror2 else Wd)
    return second @ first


_i = 12345
_chk = two_tick_batch(0.3, True)[_i]
_want = U_pal(Kp[_i], 0.3)
OUT['batch_vs_matrix'] = float(np.abs(_chk - _want).max())
print('batch two-tick matrix vs matrix:', OUT['batch_vs_matrix'])


def band_project(psi4, U):
    """project (N,4) onto the eigenspace of U with phase e^{+iE2} (positive sin), U + U^-1 scalar."""
    # U + U^-1 = 2 cos(E2) (scalar, theta = 0, proven for the palindromic step in Lean and for the old walk), so
    # U = cos E2 + i sin E2 * G with G hermitian, G^2 = 1; the band with e^{+iE2} (sin E2 > 0) is (1 + G)/2.
    H = (U - np.conj(np.swapaxes(U, 1, 2))) / 2j                 # = sin E2 * G
    c2 = np.real(np.einsum('nii->n', U)) / 4
    s2 = np.sqrt(np.clip(1 - c2 ** 2, 1e-300, None))
    G = H / s2[:, None, None]
    G[s2 < 1e-6] = 0.0          # E2 = 0 or pi: the two bands touch, amplitude there is negligible; keep half of it
    Pp = 0.5 * (np.eye(4)[None] + G)
    return np.einsum('nij,nj->ni', Pp, psi4)


def run_packet(pal, mu, k0, dvec, T=16, sigma=5.0):
    d = np.array(dvec, float); d /= np.linalg.norm(d)
    q = k0 * d
    p0 = -q                                           # velocity = -grad E, so the packet moves along +d
    c0 = L // 2
    env = np.exp(-(((n[..., 0] - c0) ** 2 + (n[..., 1] - c0) ** 2 + (n[..., 2] - c0) ** 2) / (4 * sigma ** 2)))
    spin = np.random.default_rng(1320).normal(size=4) + 1j * np.random.default_rng(1321).normal(size=4)
    psi4 = (env * np.exp(1j * (n @ p0)))[..., None] * spin            # (L,L,L,4)
    # k-space projection onto the + band of this walk's two-tick operator
    F = np.fft.fftn(psi4, axes=(0, 1, 2)).reshape(-1, 4)
    U = two_tick_batch(mu, pal)
    Fp = band_project(F, U)
    # sign convention of np.fft: psi(n) = sum F e^{+i k n}/N with k = 2pi fftfreq: consistent with Kp
    psi_k = Fp.reshape(L, L, L, 4)
    psi4 = np.fft.ifftn(psi_k, axes=(0, 1, 2))
    # predicted velocity: law averaged over the packet's momenta, v = -grad E (+ band)
    dens_k = np.sum(np.abs(psi_k) ** 2, axis=-1).reshape(-1)
    dens_k /= dens_k.sum()
    sel = dens_k > 1e-9 * dens_k.max()
    Ef = (lambda pp: E_pal(pp, mu)) if pal else (lambda pp: E_old(pp, mu))
    Ps = Kp[sel]
    h = 1e-5
    gv = np.zeros((Ps.shape[0], 3))
    def Evec(P):
        if pal:
            R1v = np.cos(2 * P[:, 0]) * np.cos(2 * P[:, 1]) * np.cos(2 * P[:, 2])
            x, y, z = P.T
            R2v = ((np.cos(2 * x) + np.cos(2 * y) + np.cos(2 * z)) / 2 - (np.cos(-2 * x + 2 * y + 2 * z) + np.cos(2 * x - 2 * y + 2 * z)
                   + np.cos(2 * x + 2 * y - 2 * z) + np.cos(2 * x + 2 * y + 2 * z)) / 8)
            s2 = np.sin(mu) ** 2 + np.cos(mu) ** 2 * (1 - R1v) / 2 - np.sin(mu) ** 2 * (1 - R2v) / 2
        else:
            r = np.cos(P[:, 0]) * np.cos(P[:, 1]) * np.cos(P[:, 2]) + np.sin(P[:, 0]) * np.sin(P[:, 1]) * np.sin(P[:, 2])
            s2 = np.sin(mu) ** 2 * r ** 2 + 1 - r ** 2
        return np.arcsin(np.sqrt(np.clip(s2, 0, 1)))
    for i in range(3):
        e = np.zeros(3); e[i] = h
        gv[:, i] = (Evec(Ps + e) - Evec(Ps - e)) / (2 * h)
    v_pred = -(dens_k[sel][:, None] * gv).sum(0)
    # evolve
    A, B = psi4[..., :2].copy(), psi4[..., 2:].copy()
    norm0 = float(np.sum(np.abs(A) ** 2 + np.abs(B) ** 2))
    cents = []
    for t in range(T + 1):
        dens = np.sum(np.abs(A) ** 2 + np.abs(B) ** 2, axis=-1)
        tot = dens.sum()
        cen = [float((dens.sum(axis=tuple(j for j in range(3) if j != i)) * np.arange(L)).sum() / tot) for i in range(3)]
        cents.append(cen)
        if t == T:
            peak = np.unravel_index(np.argmax(dens), dens.shape)
            break
        mirror = pal and (t % 2 == 1)
        A, B = tick(A, B, mu, mirror)
    cents = np.array(cents)
    ts = np.arange(T + 1)
    # velocity from the centroid, fitted over whole steps (even t) so both ticks are in
    sel_t = ts % 2 == 0
    vm = np.array([np.polyfit(ts[sel_t], cents[sel_t, i], 1)[0] for i in range(3)])
    return dict(pal=pal, mu=mu, k0=k0, dir=list(map(float, dvec)), v_measured=list(map(float, vm)), v_predicted=list(map(float, v_pred)),
                speed_measured=float(np.linalg.norm(vm)), speed_predicted=float(np.linalg.norm(v_pred)),
                along_d=float(vm @ d), sideways=float(np.linalg.norm(vm - (vm @ d) * d)),
                peak_site=[int(x) for x in peak], peak_minus_centroid=[float(peak[i] - cents[-1][i]) for i in range(3)],
                norm_ratio=float(tot / norm0))


pk = []
print('\npackets (80^3, sigma 5, 16 ticks): speed measured vs law averaged over the packet; along d; sideways')
for k0 in (0.15, 0.3):
    for mu in (0.0, 0.3):
        for name, dvec in [('+body', (1, 1, 1)), ('-body', (-1, -1, -1)), ('+face', (1, 1, 0)), ('+axis', (1, 0, 0))]:
            for pal in (False, True):
                r = run_packet(pal, mu, k0, dvec)
                r['name'] = name
                pk.append(r)
                print(f"k0={k0:4.2f} mu={mu:3.1f} {name:6s} {'pal' if pal else 'old'}  meas |v|={r['speed_measured']:.5f} pred {r['speed_predicted']:.5f}  "
                      f"v_meas={np.round(r['v_measured'], 4)} v_pred={np.round(r['v_predicted'], 4)} side {r['sideways']:.4f}  norm ratio {r['norm_ratio']:.9f}")
OUT['packets'] = pk
# differences +body vs -body
pdiff = []
for k0 in (0.15, 0.3):
    for mu in (0.0, 0.3):
        for pal in (False, True):
            a = [r for r in pk if r['k0'] == k0 and r['mu'] == mu and r['pal'] == pal and r['name'] == '+body'][0]
            b = [r for r in pk if r['k0'] == k0 and r['mu'] == mu and r['pal'] == pal and r['name'] == '-body'][0]
            pdiff.append(dict(k0=k0, mu=mu, pal=pal, speed_plus=a['speed_measured'], speed_minus=b['speed_measured'],
                              diff=a['speed_measured'] - b['speed_measured'],
                              pred_diff=a['speed_predicted'] - b['speed_predicted']))
OUT['packet_plus_minus_body'] = pdiff
print('\n+body minus -body speed:'); [print(d) for d in pdiff]

json.dump(OUT, open('<local-path>', 'w'), indent=1, default=float)
