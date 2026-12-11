"""run1624 part C: null vectors of M (Q_M = sum a_i^2 - (sum a_i)^2 = 0), parametrisation, counts, directions, tetrahedron."""
import numpy as np, itertools, math, json, subprocess
from math import gcd
from scipy.special import sph_harm_y
SP = '/private/tmp/the assistant-501/<local-path>'
OUT = {}
def P(*a): print(*a, flush=True)
EPS = np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]], float)/2   # s_i

def load(fn):
    rows = [tuple(map(int, l.split())) for l in open(fn)]
    rows.append((0,0,0,1))           # s = 0 case skipped in the C loop: the link n_4 itself
    full = set()
    for r in rows:
        for p in set(itertools.permutations(r)): full.add(p)
    return np.array(sorted(full), dtype=np.int64)
# independent brute-force check at T=24
def brute(T):
    out = []
    R = range(-T//2-1, T+1)
    for a in itertools.product(R, repeat=4):
        t = sum(a)
        if 0 < t <= T and sum(x*x for x in a) == t*t and gcd(gcd(a[0], a[1]), gcd(a[2], a[3])) == 1: out.append(a)
    return sorted(out)
subprocess.run([SP+'/nullenum', '24', SP+'/null24.txt'])
c = load(SP+'/null24.txt'); b = np.array(brute(24))
OUT['check C enumerator vs brute force T=24'] = (c.shape == b.shape and bool((c == b).all()), len(c))
P(OUT['check C enumerator vs brute force T=24'])
A = load(SP+'/null1000.txt')
t = A.sum(1); assert (A**2).sum(1).tolist() == (t**2).tolist()
X = A@EPS
P("null vectors t<=1000:", len(A), "|x|/t range:", float((np.linalg.norm(X, axis=1)/t).min()), float((np.linalg.norm(X, axis=1)/t).max()), "sqrt3/2 =", math.sqrt(3)/2)
counts = {}
for T in (10, 30, 100, 300, 1000):
    nT = int((t <= T).sum()); counts[T] = nT
    P(" T", T, "N", nT, "N/T^2", nT/T**2)
OUT['count primitive null vectors with 0<t<=T'] = counts
OUT['N/T^2'] = {T: counts[T]/T**2 for T in counts}
# nonnegative cone
nn = A[(A >= 0).all(1)]
OUT['all a_i>=0 null primitive vectors (t<=1000)'] = nn.tolist()
# number with t at most T and number of directions occupied at each t
# fraction with all signs mixed
OUT['fraction of null vectors with some a_i<0'] = float(((A < 0).any(1)).mean())
# parametrisation check: every null vector with s=a2+a3+a4 != 0 equals projection of (b) -> formula
def param(b2, b3, b4):
    s = b2+b3+b4; e2 = b2*b3+b2*b4+b3*b4
    v = np.array([-e2, s*b2, s*b3, s*b4], dtype=object)
    g = 0
    for z in v: g = gcd(g, int(z))
    return tuple(int(z)//g for z in v) if g else None
ok = True; cnt = 0
for b2, b3, b4 in itertools.product(range(-12, 13), repeat=3):
    if b2+b3+b4 == 0: continue
    v = param(b2, b3, b4)
    if v is None: continue
    tv = sum(v)
    if tv < 0: v = tuple(-z for z in v); tv = -tv
    assert sum(z*z for z in v) == tv*tv
    cnt += 1
OUT['formula a=(-e2(b), s b2, s b3, s b4)/g: all null, checked b in [-12,12]^3'] = cnt
# every enumerated vector with a2+a3+a4 != 0 is reproduced by its own b
rep = sum(1 for a in A[:20000] if (a[1]+a[2]+a[3]) != 0 and (param(int(a[1]), int(a[2]), int(a[3])) in (tuple(a), tuple(-a))))
OUT['reproduced by param from own b (first 20000)'] = (rep, int(sum(1 for a in A[:20000] if (a[1]+a[2]+a[3]) != 0)))
P(OUT['reproduced by param from own b (first 20000)'])
# directions and spherical harmonic anisotropy
def dirs(T):
    m = t <= T
    x = X[m]; u = x/np.linalg.norm(x, axis=1)[:, None]
    return u
def aniso(u, lmax=10):
    th = np.arccos(np.clip(u[:, 2], -1, 1)); ph = np.arctan2(u[:, 1], u[:, 0])
    res = {}
    for l in range(1, lmax+1):
        s = 0.0
        for m in range(-l, l+1):
            y = sph_harm_y(l, m, th, ph).mean()
            s += abs(y)**2
        res[l] = math.sqrt(s)/math.sqrt((2*l+1)/(4*math.pi))
    return res
OUT['anisotropy rho_l (0 uniform, 1 delta) of null directions, count weighted'] = {}
for T in (10, 30, 100, 300, 1000):
    r = aniso(dirs(T)); OUT['anisotropy rho_l (0 uniform, 1 delta) of null directions, count weighted'][T] = {l: float(v) for l, v in r.items()}
    P("T", T, {l: round(v, 5) for l, v in r.items()})
# covering: largest empty cap radius estimated via random test points
rng = np.random.default_rng(1)
tp = rng.normal(size=(1500, 3)); tp /= np.linalg.norm(tp, axis=1)[:, None]
OUT['max over 1500 random sphere points of angle (deg) to nearest null direction'] = {}
for T in (10, 30, 100, 300, 1000):
    u = dirs(T)
    mx = np.full(len(tp), -1.0)
    for i0 in range(0, len(u), 100000):
        mx = np.maximum(mx, (tp@u[i0:i0+100000].T).max(1))
    d = np.arccos(np.clip(mx, -1, 1))
    OUT['max over 1500 random sphere points of angle (deg) to nearest null direction'][T] = float(np.degrees(d.max()))
    P("T", T, "max angle to nearest null direction (deg)", np.degrees(d.max()), " x sqrt(T):", np.degrees(d.max())*math.sqrt(T), " x T:", np.degrees(d.max())*T)
# ---- tetrahedron
s = EPS
r_in = math.sqrt(3)/6; R = math.sqrt(3)/2
vol_tet = abs(np.linalg.det(s[1:]-s[0]))/6
vol_cube = 1.0
vol_ball = 4*math.pi/3*R**3
OUT['tetra'] = {'inradius': r_in, 'circumradius=c': R, 'vol_tetra': vol_tet, 'vol_cube(8 corners, with mirror)': vol_cube, 'vol_ball(radius sqrt3/2)': vol_ball,
                'tetra/ball': vol_tet/vol_ball, 'cube/ball': vol_cube/vol_ball, 'face distance check': float(abs(np.dot(np.ones(3), s[1])*2/ math.sqrt(3))/2)}
P(OUT['tetra'])
# speed bound by direction: radial function of tetra; sampled directions
u = tp
# face planes of tetra: n_f . x <= r_in with outward normals = -s_i/|s_i| for face opposite s_i
nrm = -s/np.linalg.norm(s, axis=1)[:, None]
rad = r_in/ (u@nrm.T).max(1)
OUT['tetra radial function (speed bound by direction) min/mean/max'] = [float(rad.min()), float(rad.mean()), float(rad.max())]
OUT['fraction of the solid angle where max forward speed < c/2'] = float((rad < R/2).mean())
cube_rad = 0.5/np.abs(u).max(1)
OUT['cube radial function min/mean/max'] = [float(cube_rad.min()), float(cube_rad.mean()), float(cube_rad.max())]
# velocity density test: all a>=0, t=T : points a/T ; covering radius of simplex grid -> error <= sup norm
rng = np.random.default_rng(2)
errs = {}
for Tt in (10, 100, 1000, 10000):
    e = []
    for _ in range(2000):
        lam = rng.dirichlet([1, 1, 1, 1]); v = lam@s
        a = np.floor(lam*Tt).astype(int); rem = Tt-a.sum()
        frac = lam*Tt - a; idx = np.argsort(-frac)[:rem]; a[idx] += 1
        e.append(np.linalg.norm(a/Tt@s - v))
    errs[Tt] = float(max(e))
OUT['max velocity error to nearest a>=0 vector with t=T (2000 random targets in the tetra)'] = errs
P(errs)
json.dump(OUT, open('<local-path>', 'w'), indent=1, default=str)
