"""Run 2199: the atom's field from counting and Poisson (Thomas-Fermi), Tietz's lens, the filling order.

Atomic units. Sections:
  A  Thomas-Fermi chi: BVP on s = ln x (plus a shooting cross-check)
  B  Tietz 1/(1+ax)^2 against TF
  C  zero-energy thresholds (Sturmian) of the universal TF well: Z_c(n,l)   [mu = 0 for the neutral TF atom]
  D  energy filling Z = 1..120 in TF + Latter's tail (and Tietz + Latter, and bare TF counts)
  E  Mercator: x chi(x) against t = ln x, sech^2 fit (a guide only)
"""
import numpy as np
from scipy.integrate import solve_bvp, solve_ivp
from scipy.linalg import eigvalsh_tridiagonal
from scipy.optimize import minimize_scalar, curve_fit, brentq

np.set_printoptions(linewidth=140)
B0 = 0.5 * (3 * np.pi / 4) ** (2.0 / 3.0)  # b = B0 Z^(-1/3) = 0.885341 Z^(-1/3)
print(f"b0 = 0.5 (3 pi/4)^(2/3) = {B0:.6f}")

# ---------------------------------------------------------------- A: Thomas-Fermi
def tf_bvp(x0=1e-8, x1=1e4, tol=1e-10):
    s = np.linspace(np.log(x0), np.log(x1), 1500)
    x = np.exp(s)
    guess = np.vstack([1 / (1 + 0.54 * x) ** 2, -2 * 0.54 * x / (1 + 0.54 * x) ** 3])

    def f(s, y):
        x = np.exp(s)
        c = np.maximum(y[0], 0.0)
        return np.vstack([y[1], y[1] + x ** 1.5 * c ** 1.5])

    def bc(ya, yb):
        return np.array([ya[0] - 1.0, yb[1] + 3 * yb[0]])  # chi(x0) = 1, chi ~ 144/x^3 at x1

    def jac(s, y):  # analytic Jacobian (the finite-difference one cost about 1 GB of memory)
        x = np.exp(s)
        c = np.maximum(y[0], 0.0)
        J = np.zeros((2, 2, s.size))
        J[0, 1] = 1.0
        J[1, 0] = 1.5 * x ** 1.5 * np.sqrt(c)
        J[1, 1] = 1.0
        return J

    sol = solve_bvp(f, bc, s, guess, fun_jac=jac, tol=tol, max_nodes=100000)
    return sol


sol = tf_bvp()
print("\n== A. Thomas-Fermi chi'' = chi^(3/2)/sqrt(x)")
print("BVP status", sol.status, sol.message, "nodes", sol.x.size)
x0 = 1e-8
B_bvp = sol.sol(np.log(x0))[1] / x0 - 2 * np.sqrt(x0)  # chi' = B + 2 sqrt(x) + ...
print(f"chi'(0) from BVP (x1 = 1e4): {B_bvp:.7f}")
sol5 = tf_bvp(x1=1e5)
B5 = sol5.sol(np.log(x0))[1] / x0 - 2 * np.sqrt(x0)
print(f"chi'(0) from BVP (x1 = 1e5): {B5:.7f}   (memory: -1.588071)")


def shoot(B, xmax=60.0):
    xs = 1e-6
    y0 = [1 + B * xs + 4 / 3 * xs ** 1.5, B + 2 * xs ** 0.5]

    def rhs(x, y):
        return [y[1], np.maximum(y[0], 0) ** 1.5 / np.sqrt(x)]

    def cross(x, y):
        return y[0]
    cross.terminal = True

    def blow(x, y):
        return y[1]
    blow.terminal = True
    r = solve_ivp(rhs, (xs, xmax), y0, rtol=1e-12, atol=1e-14, events=[cross, blow])
    if r.t_events[0].size:
        return -1, r.t_events[0][0]
    if r.t_events[1].size:
        return +1, r.t_events[1][0]
    return 0, xmax


lo, hi = -1.60, -1.58
for _ in range(60):
    mid = 0.5 * (lo + hi)
    sgn, xe = shoot(mid)
    if sgn < 0:
        lo = mid
    else:
        hi = mid
print(f"chi'(0) from shooting (bisection, 60 steps): {0.5*(lo+hi):.10f}; last escape at x = {xe:.1f}")

SL = np.log(x0)
SH = np.log(1e5)


def chi(x):
    x = np.asarray(x, dtype=float)
    out = np.empty_like(x)
    s = np.log(np.maximum(x, 1e-300))
    m1 = x < x0
    m3 = s > SH
    m2 = ~(m1 | m3)
    out[m1] = 1 + B5 * x[m1]
    out[m2] = sol5.sol(s[m2])[0]
    c_end = sol5.sol(SH)[0] * 1e15
    out[m3] = c_end / x[m3] ** 3
    return out


for xv in [0.1, 1, 2, 5, 10, 20, 50, 100, 1000]:
    print(f"  chi({xv}) = {chi(np.array([xv]))[0]:.6e}   144/x^3 = {144/xv**3:.3e}")
# charge inside x: Q(x)/Z = 1 - chi(x) + x chi'(x)
for xv in [1, 2, 5, 10, 20]:
    s = np.log(xv)
    c, xc1 = sol5.sol(s)
    print(f"  fraction of electrons inside x = {xv}: {1 - c + xc1:.4f}")

# ---------------------------------------------------------------- B: Tietz
print("\n== B. Tietz chi_T = 1/(1 + a x)^2 against TF")
xg = np.exp(np.linspace(np.log(1e-3), np.log(50), 3000))
cg = chi(xg)


def tietz(x, a):
    return 1 / (1 + a * x) ** 2


def rep(a, label):
    t = tietz(xg, a)
    rel = (t - cg) / cg
    def mx(lim):
        m = xg <= lim
        return np.max(np.abs(rel[m]))
    print(f"  {label:34s} a = {a:.5f}: max |rel dev| x<=1: {mx(1):.3f}, x<=5: {mx(5):.3f}, x<=10: {mx(10):.3f}, "
          f"x<=20: {mx(20):.3f}; max |abs dev| x<=50: {np.max(np.abs(t-cg)):.4f}; "
          f"rel at x=20: {np.interp(20, xg, rel):+.2f}, x=50: {rel[-1]:+.2f}")


rep(0.53625, "Tietz's own (memory)")
rep(-B5 / 2, "slope at 0 (a = -chi'(0)/2)")
a_abs = minimize_scalar(lambda a: np.max(np.abs(tietz(xg, a) - cg)), bounds=(0.3, 1), method="bounded").x
rep(a_abs, "minimax absolute on x<=50")
m10 = xg <= 10
a_rel10 = minimize_scalar(lambda a: np.max(np.abs(tietz(xg[m10], a) / cg[m10] - 1)), bounds=(0.3, 1),
                          method="bounded").x
rep(a_rel10, "minimax relative on x<=10")
# electrostatic-energy-like weight: integrand chi^(5/2)/sqrt(x) dominates the TF energy; LS in that measure
w = np.gradient(np.log(xg)) * xg * cg ** 2.5 / np.sqrt(xg)
a_ls = minimize_scalar(lambda a: np.sum(w * (tietz(xg, a) / cg - 1) ** 2), bounds=(0.3, 1), method="bounded").x
rep(a_ls, "LS rel, weight x^(1/2) chi^(5/2)")

# ---------------------------------------------------------------- radial solvers (Sturm sequence)
# A first version used eigvalsh_tridiagonal on W^(-1/2) A W^(-1/2); with W = r^2 (or x chi) spanning 30 decades it
# gave spurious levels (slip, see lab notes). The count of negative pivots of the LDL^T of the tridiagonal
# T(lam) = A - lam W equals the number of eigenvalues of the pencil below lam (W > 0): bisection on that count.
def neg_count(base, wgt, lam, h):
    """base: (N, P) diagonal of A for P problems; wgt: (N,) or (N, P); lam: (P, K). Off-diagonal -1/h^2."""
    off2 = 1.0 / h ** 4
    W = wgt if wgt.ndim == 2 else wgt[:, None]
    d = base[0][:, None] - lam * W[0][:, None]
    cnt = (d < 0).astype(np.int32)
    for i in range(1, base.shape[0]):
        d = np.where(d == 0, 1e-300, d)
        d = base[i][:, None] - lam * W[i][:, None] - off2 / d
        cnt += d < 0
    return cnt


def bisect_levels(base, wgt, h, K, lo, hi, steps=46):
    P = base.shape[1]
    kk = np.arange(K)[None, :].repeat(P, 0)
    L = np.full((P, K), lo, dtype=float) if np.ndim(lo) == 0 else np.repeat(np.asarray(lo, float)[:, None], K, 1)
    Hh = np.full((P, K), hi, dtype=float)
    for _ in range(steps):
        M = 0.5 * (L + Hh)
        c = neg_count(base, wgt, M, h)
        up = c > kk
        Hh = np.where(up, M, Hh)
        L = np.where(up, L, M)
    top = neg_count(base, wgt, np.full((P, 1), hi), h)[:, 0]
    return 0.5 * (L + Hh), top  # level k exists below hi iff k < top


print("\n== C. zero-energy thresholds of the universal TF well  -u'' + l(l+1)u/x^2 = g chi(x) u / x")
LET = "spdfghiklmno"


def sturm_thresholds(wellfun, ls, K, t0=-14.0, t1=18.0, h=0.004, gmax=400.0):
    t = np.arange(t0, t1, h)[1:]
    wgt = wellfun(np.exp(t))
    base = np.stack([np.full_like(t, 2 / h ** 2 + (l + 0.5) ** 2) for l in ls], axis=1)
    g, top = bisect_levels(base, wgt, h, K, 0.0, gmax)
    return g


aT = 0.53625
print("Check on Tietz's well (exact answer g_c = a k(k+1), k = n + l):")
gT = sturm_thresholds(lambda x: x * tietz(x, aT), range(4), 4)
for l in range(4):
    exact = [aT * (nr + 2 * l + 1) * (nr + 2 * l + 2) for nr in range(4)]
    print(f"  l={l}: g = {np.round(gT[l], 5)}  exact {np.round(exact, 5)}")

ls = list(range(6))
gA = sturm_thresholds(lambda x: x * chi(x), ls, 8)
gB = sturm_thresholds(lambda x: x * chi(x), ls, 8, t0=-16, t1=22, h=0.003)
thr = []
for l in ls:
    for nr in range(8):
        g, g2 = gA[l, nr], gB[l, nr]
        if g < 399:
            n = nr + l + 1
            thr.append(((g / (2 * B0)) ** 1.5, n, l, g, abs(g - g2) / g))
thr.sort()
print("TF thresholds Z_c = (g_c/(2 b0))^(3/2): orbital binds (E < 0 = mu) for Z > Z_c")
print("  orbital  n+l   g_c        Z_c     (rel change on a finer, longer grid)")
for Zc, n, l, g, dg in thr:
    if Zc < 200:
        print(f"  {n}{LET[l]:2s}    {n+l:2d}  {g:9.4f}  {Zc:8.2f}   {dg:.1e}")
mad = sorted([(n + l, n, l) for n in range(1, 10) for l in range(n)])
mad_seq = [f"{n}{LET[l]}" for k, n, l in mad if k <= 8]
tf_seq = [f"{n}{LET[l]}" for Zc, n, l, g, dg in thr if Zc < 200]
print("Madelung order:", " ".join(mad_seq))
print("TF threshold  :", " ".join(tf_seq))
common = [o for o in mad_seq if o in tf_seq]
pos = {o: i for i, o in enumerate(tf_seq)}
inv = [(a, b) for i, a in enumerate(common) for b in common[i + 1:] if pos[a] > pos[b]]
print(f"pairs out of Madelung order ({len(common)} subshells): {len(inv)}: {inv}")
cum = 0
first_mad = {}
for k, n, l in mad:
    first_mad[f"{n}{LET[l]}"] = cum + 1
    cum += 2 * (2 * l + 1)
print("Z_c (TF) against Madelung's first Z for each subshell:")
for Zc, n, l, g, dg in thr:
    o = f"{n}{LET[l]}"
    if Zc < 130:
        print(f"  {o:4s} Z_c = {Zc:7.2f}   Madelung first Z = {first_mad.get(o, '-')}")
print("Fermi's estimate 0.155 (2l+1)^3 (memory):", [round(0.155 * (2 * l + 1) ** 3, 1) for l in range(4)])
print("Tietz thresholds (exact): Z_k = (a k(k+1)/(2 b0))^(3/2), a = 0.53625:",
      [round((aT * k * (k + 1) / (2 * B0)) ** 1.5, 2) for k in range(1, 9)])
print("bare TF (mu = 0) count N(Z) = sum_{Z_c < Z} 2(2l+1):")
for Z in [10, 20, 30, 50, 80, 100, 120]:
    N = sum(2 * (2 * l + 1) for Zc, n, l, g, dg in thr if Zc < Z)
    print(f"  Z = {Z:3d}: N = {N:3d}   N/Z = {N/Z:.3f}")
# within each n+l group: order by Z_c
print("order inside each n + l group by Z_c (Madelung: highest l first):")
for k in range(2, 9):
    grp = sorted([(Zc, f"{n}{LET[l]}") for Zc, n, l, g, dg in thr if n + l == k])
    print(f"  k = {k}: " + " < ".join(f"{o} ({Zc:.1f})" for Zc, o in grp))

# ---------------------------------------------------------------- D: energy filling
print("\n== D. filling by energy, Z = 1..120")
H = 0.004
TGRID = np.arange(np.log(1e-6), np.log(250.0), H)[1:]
RG = np.exp(TGRID)
LMAX = 5
KLEV = 8


def all_levels(Vfun, Zs, h=H):
    """levels E[(Z,l), k] for all Z in Zs and l = 0..LMAX-1 at once"""
    global TGRID, RG
    t = np.arange(np.log(1e-6), np.log(250.0), h)[1:]
    r = np.exp(t)
    cols, lo = [], []
    for Z in Zs:
        V = Vfun(Z, r)
        for l in range(LMAX):
            cols.append(2 / h ** 2 + (l + 0.5) ** 2 + 2 * r ** 2 * V)
            lo.append(-float(Z) ** 2)
    base = np.stack(cols, axis=1)
    lam, top = bisect_levels(base, 2 * r ** 2, h, KLEV, np.array(lo), 0.0)
    out = {}
    i = 0
    for Z in Zs:
        levs = []
        for l in range(LMAX):
            for k in range(KLEV):
                if k < top[i]:
                    levs.append((lam[i, k], k + l + 1, l))
            i += 1
        out[Z] = sorted(levs)
    return out


def V_tf_latter(Z, r):
    b = B0 * Z ** (-1 / 3)
    return np.minimum(-Z * chi(r / b) / r, -1 / r)


def V_tietz_latter(Z, r, a=0.53625):
    b = B0 * Z ** (-1 / 3)
    return np.minimum(-Z * tietz(r / b, a) / r, -1 / r)


def V_tf_bare(Z, r):
    b = B0 * Z ** (-1 / 3)
    return -Z * chi(r / b) / r


def fill(levs, Z):
    conf = {}
    left = Z
    for E, n, l in levs:
        if left <= 0:
            break
        k = min(left, 2 * (2 * l + 1))
        conf[(n, l)] = k
        left -= k
    return conf


def madelung_conf(Z):
    conf = {}
    left = Z
    for k, n, l in mad:
        if left <= 0:
            break
        c = min(left, 2 * (2 * l + 1))
        conf[(n, l)] = c
        left -= c
    return conf


# textbook exceptions (from memory): moves of electrons from Madelung's configuration
EXC = {24: {(4, 0): -1, (3, 2): 1}, 29: {(4, 0): -1, (3, 2): 1}, 41: {(5, 0): -1, (4, 2): 1},
       42: {(5, 0): -1, (4, 2): 1}, 44: {(5, 0): -1, (4, 2): 1}, 45: {(5, 0): -1, (4, 2): 1},
       46: {(5, 0): -2, (4, 2): 2}, 47: {(5, 0): -1, (4, 2): 1}, 57: {(4, 3): -1, (5, 2): 1},
       58: {(4, 3): -1, (5, 2): 1}, 64: {(4, 3): -1, (5, 2): 1}, 78: {(6, 0): -1, (5, 2): 1},
       79: {(6, 0): -1, (5, 2): 1}, 89: {(5, 3): -1, (6, 2): 1}, 90: {(5, 3): -2, (6, 2): 2},
       91: {(5, 3): -1, (6, 2): 1}, 92: {(5, 3): -1, (6, 2): 1}, 93: {(5, 3): -1, (6, 2): 1},
       96: {(5, 3): -1, (6, 2): 1}, 103: {(6, 2): -1, (7, 1): 1}}
NAMES = ("H He Li Be B C N O F Ne Na Mg Al Si P S Cl Ar K Ca Sc Ti V Cr Mn Fe Co Ni Cu Zn Ga Ge As Se Br Kr Rb Sr "
         "Y Zr Nb Mo Tc Ru Rh Pd Ag Cd In Sn Sb Te I Xe Cs Ba La Ce Pr Nd Pm Sm Eu Gd Tb Dy Ho Er Tm Yb Lu Hf Ta W "
         "Re Os Ir Pt Au Hg Tl Pb Bi Po At Rn Fr Ra Ac Th Pa U Np Pu Am Cm Bk Cf Es Fm Md No Lr Rf Db Sg Bh Hs Mt "
         "Ds Rg Cn Nh Fl Mc Lv Ts Og").split() + ["119", "120"]


def real_conf(Z):
    c = madelung_conf(Z)
    for key, dv in EXC.get(Z, {}).items():
        c[key] = c.get(key, 0) + dv
    return {k: v for k, v in c.items() if v}


def cstr(c):
    return " ".join(f"{n}{LET[l]}{v}" for (n, l), v in sorted(c.items(), key=lambda kv: (kv[0][0] + kv[0][1], kv[0][0])))


def valence(c, ref):
    keys = set(c) | set(ref)
    return {k: (c.get(k, 0), ref.get(k, 0)) for k in keys if c.get(k, 0) != ref.get(k, 0)}


NOBLE = [2, 10, 18, 36, 54, 86, 118]


def run_filling(Vfun, label, verbose=True):
    print(f"\n-- {label}")
    L = all_levels(Vfun, list(range(1, 121)))
    rows = []
    for Z in range(1, 121):
        levs = L[Z]
        c = fill(levs, Z)
        if sum(c.values()) < Z:
            print(f"  Z = {Z}: not enough bound levels")
        homo = max(E for E, n, l in levs if (n, l) in c)
        room = [E for E, n, l in levs if c.get((n, l), 0) < 2 * (2 * l + 1)]
        lumo = min(room) if room else 0.0
        rows.append((Z, c, homo, lumo, levs))
    nm = [Z for Z, c, *_ in rows if c != madelung_conf(Z)]
    nr_ = [Z for Z, c, *_ in rows if Z <= 103 and c != real_conf(Z)]
    print(f"configurations differing from Madelung's: {len(nm)} of 120: {nm}")
    print(f"configurations differing from the textbook ground state (Z <= 103, from memory): {len(nr_)} of 103: {nr_}")
    exc_hit = [Z for Z in EXC if rows[Z - 1][1] == real_conf(Z)]
    print(f"textbook exceptions reproduced: {len(exc_hit)} of {len(EXC)}: {[NAMES[Z-1] for Z in exc_hit]}")
    print("closures:")
    for Z in NOBLE:
        c = rows[Z - 1][1]
        whole = all(v == 2 * (2 * l + 1) for (n, l), v in c.items())
        new = []
        if Z < 120:
            c1 = rows[Z][1]
            new = [f"{n}{LET[l]}" for (n, l) in c1 if c1[(n, l)] != c.get((n, l), 0)]
        print(f"  Z = {Z:3d} {NAMES[Z-1]:3s}: whole subshells {whole}; Z+1 adds to {new}; gap {rows[Z-1][3]-rows[Z-1][2]:.4f}; "
              f"top {cstr(c)[-24:]}")
    gaps = sorted([(r[3] - r[2], r[0]) for r in rows if r[0] < 120], reverse=True)
    rel = sorted([((r[3] - r[2]) / abs(r[2]), r[0]) for r in rows if r[0] < 120], reverse=True)
    print("largest HOMO-LUMO gaps (a.u.):", ", ".join(f"{NAMES[Z-1]} {Z} {g:.3f}" for g, Z in gaps[:12]))
    print("largest gaps relative to |E_HOMO|:", ", ".join(f"{NAMES[Z-1]} {Z} {g:.2f}" for g, Z in rel[:12]))
    closed = [r[0] for r in rows if all(v == 2 * (2 * l + 1) for (n, l), v in r[1].items())
              and r[0] < 120 and any(k[1] == 0 and k not in r[1] for k in rows[r[0]][1])]
    print("Z with all subshells whole and Z+1 opening a new s:", closed)
    first = {}
    for Z, c, *_ in rows:
        for k in c:
            first.setdefault(f"{k[0]}{LET[k[1]]}", Z)
    print("first Z of each subshell (pred / Madelung):",
          ", ".join(f"{o} {first[o]}/{first_mad[o]}" for o in sorted(first, key=lambda o: first[o])))
    if verbose:
        print("differences from Madelung (pred vs Madelung; '= textbook' if pred equals the textbook ground state):")
        for Z in nm:
            dv = valence(rows[Z - 1][1], madelung_conf(Z))
            tag = "  = textbook" if Z <= 103 and rows[Z - 1][1] == real_conf(Z) else ""
            print(f"  {Z:3d} {NAMES[Z-1]:3s} " + ", ".join(f"{n}{LET[l]}: {a} vs {b}" for (n, l), (a, b) in
                                                        sorted(dv.items())) + tag)
    return rows


rows_tf = run_filling(V_tf_latter, "TF + Latter tail  V = min(-Z chi(r/b)/r, -1/r)")
print("\nTF + Latter levels (a.u.) near the top:")
for Z in [19, 20, 21, 24, 29, 55, 57, 58, 64, 79, 89, 90]:
    levs = rows_tf[Z - 1][4]
    sel = [f"{n}{LET[l]} {E:.3f}" for E, n, l in levs if E > -0.9][:9]
    print(f"  {NAMES[Z-1]:3s}: " + ", ".join(sel))
# grid check: halve h for a few Z
Lfine = all_levels(V_tf_latter, [20, 57, 90], h=0.002)
for Z in [20, 57, 90]:
    a = {(n, l): E for E, n, l in rows_tf[Z - 1][4]}
    b = {(n, l): E for E, n, l in Lfine[Z]}
    print(f"  grid check Z = {Z}: max |E(h) - E(h/2)| = {max(abs(a[k]-b[k]) for k in a if k in b):.2e}")
rows_tl = run_filling(V_tietz_latter, "Tietz (a = 0.53625) + Latter tail  (the 2198 lens, lambda = 2 Z R, R = b/a)",
                      verbose=True)
print("\n-- bare TF (no tail), bound levels at E < 0 counted on the r-grid (cross-check of C):")
Lb = all_levels(V_tf_bare, [10, 20, 50, 100])
for Z in [10, 20, 50, 100]:
    N = sum(2 * (2 * l + 1) for E, n, l in Lb[Z] if E < -1e-9)
    Nc = sum(2 * (2 * l + 1) for Zc, n, l, g, dg in thr if Zc < Z)
    print(f"  Z = {Z}: N(E<0) = {N}, from thresholds {Nc}")

# ---------------------------------------------------------------- E: Mercator
print("\n== E. Mercator: the zero-energy well x chi(x) against t = ln x")
t = np.linspace(-10, 8, 4000)
f = np.exp(t) * chi(np.exp(t))
i0 = np.argmax(f)
print(f"peak of x chi(x): t0 = {t[i0]:.4f} (x = {np.exp(t[i0]):.4f}), height {f[i0]:.5f}")
for tv in [-6, -4, 4, 6]:
    sl = np.interp(tv, t, np.gradient(np.log(f), t))
    print(f"  d ln(x chi)/dt at t = {tv}: {sl:+.4f}")


def sech2(t, A, t0, w):
    return A / np.cosh((t - t0) / w) ** 2


p, _ = curve_fit(sech2, t, f, p0=[f[i0], t[i0], 1.5])
res = f - sech2(t, *p)
print(f"sech^2 fit (guide only): A = {p[0]:.5f}, t0 = {p[1]:.4f} (x0 = {np.exp(p[1]):.4f}), w = {p[2]:.4f}; "
      f"max |res|/peak = {np.max(np.abs(res))/f[i0]:.3f}, rms/peak = {np.sqrt(np.mean(res**2))/f[i0]:.4f}")
for A_side, m in [("near side t < t0", t < p[1]), ("far side t > t0", t > p[1])]:
    print(f"  {A_side}: max |res|/peak = {np.max(np.abs(res[m]))/f[i0]:.3f}")
# asymmetric sech^2: different widths on the two sides
def sech2_asym(t, A, t0, w1, w2):
    w = np.where(t < t0, w1, w2)
    return A / np.cosh((t - t0) / w) ** 2


p2, _ = curve_fit(sech2_asym, t, f, p0=[f[i0], t[i0], 2, 1])
res2 = f - sech2_asym(t, *p2)
print(f"two-width sech^2: A = {p2[0]:.5f}, t0 = {p2[1]:.4f}, w_near = {p2[2]:.4f}, w_far = {p2[3]:.4f}; "
      f"max |res|/peak = {np.max(np.abs(res2))/f[i0]:.3f}")
# Tietz in the same coordinate (exact by hand: x/(1+ax)^2 = (1/(4a)) sech^2((t + ln a)/2))
for a in [aT, a_rel10]:
    ft = np.exp(t) * tietz(np.exp(t), a)
    chk = np.max(np.abs(ft - sech2(t, 1 / (4 * a), -np.log(a), 2.0)))
    print(f"Tietz a = {a:.5f}: sech^2 identity check {chk:.1e}; max |x chi_T - x chi|/peak = "
          f"{np.max(np.abs(ft - f))/f[i0]:.3f}")
# 4 alpha omega reading: sech^2 phi = 4 alpha omega with alpha = (1 - tanh phi)/2
print("reading: with phi = (t - t0)/w, sech^2 phi = 4 alpha omega, alpha = (1 - tanh phi)/2, omega = 1 - alpha")
