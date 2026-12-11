"""run2135: ctypes wrapper of carry.c and the orbit analysis (periastra by local quadratic fits, robust to tick jitter)."""
import ctypes as C, numpy as np, os
H = os.path.dirname(os.path.abspath(__file__))
lib = C.CDLL(os.path.join(H, 'carry.so'))
D = np.ctypeslib.ndpointer(dtype=np.float64, flags='C'); L = np.ctypeslib.ndpointer(dtype=np.int64, flags='C')
lib.runA.argtypes = [C.c_double] * 5 + [C.c_long, C.c_double, C.c_int, C.c_ulong, C.c_int, C.c_int, C.c_long, D, C.c_long, D, L, C.c_int, D, C.c_long, C.c_long, D]
lib.runB.argtypes = [C.c_double] * 6 + [C.c_long, C.c_double, C.c_int, C.c_int, C.c_int, C.c_ulong, C.c_long, D, C.c_long, C.c_int, D]
lib.accB_smooth.argtypes = [D, D, D, C.c_double, D]
WL = np.array([1, 8, 64, 512, 4096, 32768, 262144], np.int64)

def runA(eps, e=0.3, K=64, ellf=0.02, T=10000, norb=10, r0=0, seed=0, lev=0, exch=0, spo=4000, nspec=0, spec_skip=0):
    M = 1.0; a = M / eps; every = max(1, T // spo); nsmax = int(norb * T / every) + 2
    samp = np.zeros(nsmax * 7); win = np.zeros(4 * len(WL)); spec = np.zeros(max(1, 2 * nspec)); diag = np.zeros(16)
    ns = lib.runA(M, a, e, float(K if K else 0), ellf * a, int(T), float(norb), r0, seed, lev, exch, every, samp, nsmax, win, WL, len(WL),
                  spec, nspec, spec_skip, diag)
    S = samp[:7 * ns].reshape(ns, 7); w = win.reshape(-1, 4)
    with np.errstate(invalid='ignore', divide='ignore'):
        wst = dict(W=WL.tolist(), rms=np.sqrt(w[:, 0] / w[:, 1]).tolist(), rms_r=np.sqrt(w[:, 2] / w[:, 1]).tolist(), rms_t=np.sqrt(w[:, 3] / w[:, 1]).tolist(), n=w[:, 1].tolist())
    return S, wst, spec[:2 * nspec].reshape(-1, 2), diag

def runB(m1, m2, eps, e=0.3, K=64, ellf=0.02, T=10000, norb=10, rule=0, delay=0, r0=0, seed=0, spo=4000):
    a = (m1 + m2) / eps; every = max(1, T // spo); nsmax = int(norb * T / every) + 2; nsw = 22 if rule == 1 else 13
    samp = np.zeros(nsmax * nsw); diag = np.zeros(16)
    ns = lib.runB(m1, m2, a, e, float(K if K else 0), ellf * a, int(T), float(norb), rule, delay, r0, seed, every, samp, nsmax, nsw, diag)
    return samp[:nsw * ns].reshape(ns, nsw), diag

def accB_smooth(x, v, m, ell):
    x3 = np.zeros(6); v3 = np.zeros(6); x3[[0, 1, 3, 4]] = np.asarray(x).ravel(); v3[[0, 1, 3, 4]] = np.asarray(v).ravel(); a = np.zeros(6)
    lib.accB_smooth(x3, v3, np.asarray(m, float), ell, a); return a.reshape(2, 3)[:, :2]

def extrema(t, rel, half=None, kind='min'):
    """periastra (kind='min') or apastra of |rel|: candidates = extreme within +-half samples; local quadratic least-squares fit of r(t)
    over +-w samples (w = half/8); angle interpolated at the fitted time. Returns times, angles (unwrapped), radii."""
    r = np.hypot(rel[:, 0], rel[:, 1]); ang = np.unwrap(np.arctan2(rel[:, 1], rel[:, 0])); n = len(r)
    s = 1 if kind == 'min' else -1; half = half or 200; w = max(3, half // 8)
    out = []
    for i in range(half, n - half):
        seg = s * r[i - half:i + half + 1]
        if seg.argmin() != half: continue
        j = np.arange(i - w, i + w + 1); tt = t[j] - t[i]; c = np.polyfit(tt, r[j], 2)
        tm = -c[1] / (2 * c[0]); tm = np.clip(tm, tt[0], tt[-1])
        out.append((t[i] + tm, np.interp(t[i] + tm, t[j], ang[j]), np.polyval(c, tm)))
    return np.array(out).reshape(-1, 3)

def advance(t, rel, spo):
    """mean periastron advance per orbit, its sd, slope fit, and (a_o, e_o) from mean r_p, r_a"""
    half = max(5, spo // 10)
    pe = extrema(t, rel, half, 'min'); ap = extrema(t, rel, half, 'max')
    if len(pe) < 3: return dict(n=len(pe), adv=None)
    d = np.diff(pe[:, 1]) - 2 * np.pi; k = np.arange(len(pe)); sl = np.polyfit(k, pe[:, 1], 1)[0] - 2 * np.pi
    rp = pe[:, 2].mean(); rap = ap[:, 2].mean() if len(ap) else np.nan
    ao = (rp + rap) / 2; eo = (rap - rp) / (rap + rp)
    return dict(n=len(pe), adv=float(d.mean()), sd=float(d.std()), slope=float(sl), a_o=float(ao), e_o=float(eo),
                rp_sd=float(pe[:, 2].std()), ra_sd=float(ap[:, 2].std()) if len(ap) else None, peri=pe.tolist())
