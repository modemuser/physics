"""Run 1249. A place whose clock goes to nothing, seen from outside. See lab_notes.md.
One line of links, one link a tick. The step with the ruler in it (BOD-032, put in):
turn mu + th at even ticks and mu - th at odd ticks, mu = m*N, cos th = N/L.
A tick: the coin (cos a, -i sin a) on the two amounts at a place (A goes to lower x, B to higher x),
then A moves one link down, B one link up (as run 1236; my own code). Ends send back what reaches them.
Usage: run.py q1|q2|q3|q4  (writes results/<q>.json)"""
import sys, json, numpy as np
from scipy.optimize import brentq
OUT = 'sims/run1249/results/'

def coins(N, Lr, m):
    s = np.clip(N / Lr, -1, 1); th = np.arccos(s); mu = m * N
    return [(np.cos(mu + th), np.sin(mu + th)), (np.cos(mu - th), np.sin(mu - th))]

def tick(A, B, cs):
    c, s = cs; A2 = c * A - 1j * s * B; B2 = -1j * s * A + c * B
    A = np.roll(A2, -1); B = np.roll(B2, 1); A[-1] = B2[-1]; B[0] = A2[0]
    return A, B

def NL_of_u(u): return (1 - u) / (1 + u), (1 + u) ** 2
def u_of_s(s): return 0.0 if s >= 1 else brentq(lambda u: (1 - u) / (1 + u) ** 3 - s, 0, 1)

# ---------------------------------------------------------------- Q1: one place, one layer; the sum law
def q1():
    out = {}
    for s in (1.0, 0.5, 0.2, 0.1, 0.05):
        n = 41; u = np.zeros(n); u[20] = u_of_s(s); N, Lr = NL_of_u(u); cs = coins(N, Lr, 0.0)
        row = []
        for ph in (0, 1):                       # an impulse on one link arriving at the place, at either tick
            A = np.zeros(n, complex); B = np.zeros(n, complex); B[20] = 1.0
            A, B = tick(A, B, cs[ph])
            row.append(dict(through=float(abs(B[21]) ** 2), back=float(abs(A[19]) ** 2)))
        out[f"one place s={s}"] = dict(by_tick=row, law_through=s * s, law_back=1 - s * s)
    # the sum law on a small region of a line, two angles in turn, an arbitrary profile
    rng = np.random.default_rng(1249)
    for trial, (n, m) in enumerate(((6, 0.0), (9, 0.0), (9, 0.3))):
        sv = rng.uniform(0.05, 1.0, n); u = np.array([u_of_s(x) for x in sv]); N, Lr = NL_of_u(u)
        s_ = np.clip(N / Lr, -1, 1); th = np.arccos(s_); mu = m * N
        # links: inner right-going (p->p+1) p=0..n-2, inner left-going (p+1->p); in: (-1->0), (n->n-1)
        def blocks(ph):
            a = mu + th if ph == 0 else mu - th
            idx = {}; L = []
            for p in range(n - 1): L.append(('R', p)); L.append(('L', p + 1))
            for i, l in enumerate(L): idx[l] = i
            ni = len(L); T = np.zeros((ni, ni), complex); Bm = np.zeros((ni, 2), complex)
            # arrivals at place p: from left = R link leaving p-1 (inner if p>=1, else in-link 0),
            # from right = L link leaving p+1 (inner if p<=n-2, else in-link 1)
            for p in range(n):
                c, sn = np.cos(a[p]), np.sin(a[p])
                fromL = ('R', p - 1) if p >= 1 else None; fromR = ('L', p + 1) if p <= n - 2 else None
                for out_l, (wl, wr) in ((('R', p), (c, -1j * sn)), (('L', p), (-1j * sn, c))):
                    if out_l not in idx: continue
                    o = idx[out_l]
                    if fromL is None: Bm[o, 0] += wl
                    else: T[o, idx[fromL]] += wl
                    if fromR is None: Bm[o, 1] += wr
                    else: T[o, idx[fromR]] += wr
            return T, Bm
        (T0, B0), (T1, B1) = blocks(0), blocks(1)
        hU = max(np.abs(T0 @ T0.conj().T + B0 @ B0.conj().T - np.eye(len(T0))).max(),
                 np.abs(T1 @ T1.conj().T + B1 @ B1.conj().T - np.eye(len(T1))).max())
        Ts = [T0, T1]; Bs = [B0, B1]; Nt = 4000; held = 0.0; rem = 0.0
        for s0 in (0, 1):
            X = Bs[s0].copy(); R = np.eye(len(T0), dtype=complex)
            for t in range(Nt):
                held += np.sum(abs(X) ** 2); X = Ts[(s0 + 1 + t) % 2] @ X
            for t in range(Nt): R = Ts[(s0 + t) % 2] @ R
            rem += np.sum(abs(R) ** 2)
        ni = len(T0); enter = (np.sum(abs(B0) ** 2) + np.sum(abs(B1) ** 2)) / 4
        out[f"sum law region n={n} m={m}"] = dict(s=sv.round(3).tolist(), hU_err=float(hU), held_total=float(held),
            law=float(2 * ni - rem), per_arrival=float(held / 4), n_minus_1=n - 1, entering_one_tick=float(enter),
            held_given_entered=float(held / 4 / enter), product=float(enter * held / 4 / enter))
    return out

# ---------------------------------------------------------------- packets
def light_packet(x, xc, sig, k0, comp):
    g = np.exp(-(x - xc) ** 2 / (4 * sig * sig) + 1j * k0 * x); g /= np.sqrt(np.sum(abs(g) ** 2))
    z = np.zeros_like(g)
    return (g, z) if comp == 'A' else (z, g)

def body_packet(x, xc, sig, k0, m):
    """Moving right on the free line with turn m, its own branch (E in (0, pi))."""
    n = len(x); k = 2 * np.pi * np.fft.fftfreq(n); g = np.exp(-(k - k0) ** 2 * sig * sig) * np.exp(-1j * k * xc)
    A = np.zeros(n, complex); B = np.zeros(n, complex)
    for j in np.nonzero(abs(g) > 1e-14)[0]:
        C = np.array([[np.cos(m), -1j * np.sin(m)], [-1j * np.sin(m), np.cos(m)]])
        U = np.diag([np.exp(1j * k[j]), np.exp(-1j * k[j])]) @ C
        lam, V = np.linalg.eig(U); E = -np.angle(lam); i = int(np.argmax(E)); v = V[:, i]
        v = v * np.exp(-1j * np.angle(v[1]))
        A[j], B[j] = g[j] * v[0], g[j] * v[1]
    A = np.fft.ifft(A) * n; B = np.fft.ifft(B) * n; nr = np.sqrt(np.sum(abs(A) ** 2 + abs(B) ** 2))
    return A / nr, B / nr

def spectrum_E(A, B, m=0.0):
    """Share of the packet by |sin E|, E from the free law cos E = cos m cos k (light: E = k)."""
    k = 2 * np.pi * np.fft.fftfreq(len(A)); w = abs(np.fft.fft(A)) ** 2 + abs(np.fft.fft(B)) ** 2; w /= w.sum()
    sE = np.sqrt(np.clip(1 - (np.cos(m) * np.cos(k)) ** 2, 0, 1)); return sE, w

# ---------------------------------------------------------------- Q2 / Q4a: jump against ramp, a slab
def slab(s_min, w, kind, D=400, x0=1500):
    pad_after = 1500
    if kind == 'light-wide': sig = 100
    elif kind == 'light-short': sig = 2
    else: sig = 16
    x0 = max(x0, int(10 * sig) + 200)
    n = x0 + 2 * w + D + 300; x = np.arange(n, dtype=float)   # both ends take off what reaches them
    sx = np.ones(n)
    for i in range(w): sx[x0 + i] = 1 - (1 - s_min) * (i + 1) / (w + 1)       # w layers between 1 and s_min
    sx[x0 + w: x0 + w + D] = s_min
    for i in range(w): sx[x0 + w + D + i] = s_min + (1 - s_min) * (i + 1) / (w + 1)
    u = np.array([u_of_s(v) for v in sx]); N, Lr = NL_of_u(u)
    m = 0.2 if kind == 'body' else 0.0
    cs = coins(N, Lr, m)
    xc = x0 - 6 * sig - 20
    if kind == 'body': A, B = body_packet(x, xc, sig, 0.3, m); k0 = 0.3
    else:
        k0 = 0.3 if kind == 'light-k0.3' else 0.0
        A, B = light_packet(x, xc, sig, k0, 'B')
    sE, wE = spectrum_E(A, B, m)
    if kind == 'body':
        top = max(np.sin(m * NL_of_u(u_of_s(s_min))[0]), s_min); band = float(wE[sE < top].sum())
    else:
        top = s_min; band = float(wE[sE < s_min].sum())
    x_end = x0 + 2 * w + D
    t_ramp = 2 * np.sum(1 / sx[x0:x0 + w]) if w else 0
    t_e = int(x0 - xc + 4 * sig + t_ramp + D / max(s_min, 1e-9) * 0.9)
    T_end = int(x0 - xc + 8 * sig + 2 * t_ramp + 2.2 * D / s_min + 400)
    held = 0.0; early = None; lostL = 0.0; lostR = 0.0; deep = np.zeros(n); xd = x0 - 2
    for t in range(T_end):
        e = abs(A) ** 2 + abs(B) ** 2; held += e[x0:x_end].sum(); np.maximum(deep, e, out=deep)
        if t == t_e: early = float(e[:xd].sum() + lostL)            # all that is left of the slab then went back
        A, B = tick(A, B, cs[t % 2]); lostL += abs(B[0]) ** 2; lostR += abs(A[-1]) ** 2; B[0] = 0; A[-1] = 0   # the ends take off what reaches them
    e = abs(A) ** 2 + abs(B) ** 2; back = float(e[:xd].sum() + lostL); through = float(e[x_end + 2:].sum() + lostR); inside = float(e[x0:x_end].sum())
    if early is None: early = back
    # deepest single place reached with more than 1e-6 of the squares, counted from x0
    reach = int(np.nonzero(deep[x0:x_end] > 1e-6)[0].max()) if np.any(deep[x0:x_end] > 1e-6) else -1
    return dict(s_min=s_min, w=w, kind=kind, band_share=band, band_top=float(top), entered=1 - early, back_early=early,
                back_total=back, through=through, inside_at_end=inside, squares=float(e.sum()), held=float(held),
                held_given_entered=float(held / max(1 - early, 1e-300)), deepest_place=reach,
                place_share_at_s_min_start=float(deep[x0 + w]) if w < x_end - x0 else None, T_end=T_end)

def q2():
    res = []
    for kind in ('light-long', 'light-k0.3', 'light-short', 'body'):
        for s_min in (0.5, 0.2, 0.1, 0.05):
            for w in (0, 2, 4, 8, 16):
                r = slab(s_min, w, kind); res.append(r)
                print(json.dumps({k: (round(v, 6) if isinstance(v, float) else v) for k, v in r.items()}), flush=True)
    for s_min in (0.5, 0.2, 0.1, 0.05):
        r = slab(s_min, 0, 'light-wide'); r['guess_back'] = ((1 - s_min) / (1 + s_min)) ** 2; res.append(r)
        print(json.dumps({k: (round(v, 6) if isinstance(v, float) else v) for k, v in r.items()}), flush=True)
    return res

# ---------------------------------------------------------------- Q3: paper one's profile
def profile_line(RH, inside=False, length=52):
    """Places at r = RH, RH+1, ... (the last place, r = RH, has N = 0: a quarter turn).
    inside=True: places at r = RH/2 + 1/2, ..., the line goes on into the mirror side (N < 0).
    Far out u is tapered smoothly to nothing between 20 RH and 40 RH (a device to start in free line)."""
    r0 = RH / 2 + 0.5 if inside else RH
    r = r0 + np.arange(int(length * RH) + 1, dtype=float)
    tap = np.clip((r - 20 * RH) / (20 * RH), 0, 1); tap = np.cos(np.pi / 2 * tap) ** 2
    u = RH / r * tap; N, Lr = NL_of_u(u)
    return r, u, N, Lr

def t_law(r, N, Lr, sinE, r_det):
    """Twice the time from r_det down to the turning place and back, group speed sqrt(s^2 - sin^2E)/cos E."""
    s = N / Lr; ok = (r <= r_det) & (s > abs(sinE)) & (r > r[0])
    if not np.any(ok): return np.nan, np.nan
    v = np.sqrt(s[ok] ** 2 - sinE ** 2) / np.sqrt(1 - sinE ** 2)
    rt = r[ok].min(); return float(2 * np.sum(1 / v)), float(rt)

def light_profile(RH, kind, inside=False):
    if kind == 'fixed-links': sig, k0 = 20.0, 0.3
    else: sig, k0 = 2.0 * RH, 4.0 / RH
    rc = 40 * RH + 6 * sig + 20
    r, u, N, Lr = profile_line(RH, inside, length=(rc + 7 * sig) / RH); n = len(r)
    A, B = light_packet(r, rc, sig, -k0, 'A')
    cs = coins(N, Lr, 0.0); r_det = 40 * RH
    sE, wE = spectrum_E(A, B)
    # the law averaged over the packet's momenta: return time and turning place for each |sin E|
    sel = wE > 1e-6 * wE.max(); ts = []; rts = []; ws = []
    for se, ww in zip(sE[sel], wE[sel]):
        tl, rt = t_law(r, N, Lr, se, r_det); ts.append(tl); rts.append(rt); ws.append(ww)
    ts = np.array(ts); rts = np.array(rts); ws = np.array(ws); okk = np.isfinite(ts)
    t_pred = float(np.sum(ts[okk] * ws[okk]) / ws[okk].sum()) + (rc - r_det)
    gap_pred = float(np.sum((rts[okk] - RH) * ws[okk]) / ws[okk].sum())
    reach_grain = float(wE[sE < N[1] / Lr[1]].sum()) if not inside else None
    i_det = int(np.searchsorted(r, r_det)); i_h = int(np.searchsorted(r, RH))
    T_end = int(2.0 * t_pred + 12 * sig); flux_t = 0.0; flux = 0.0; early = 0.0; lost = 0.0
    deep = np.zeros(n); ever_in = 0.0; t_half = 0.5 * t_pred
    for t in range(T_end):
        f = abs(B[i_det]) ** 2; flux += f; flux_t += f * t          # B moves out one link a tick there: the flux out
        if t < t_half: early = flux
        if t % 4 == 0:
            e = abs(A) ** 2 + abs(B) ** 2; np.maximum(deep, e, out=deep)
            if inside: ever_in = max(ever_in, float(e[:i_h].sum()))
        A, B = tick(A, B, cs[t % 2]); lost += abs(A[-1]) ** 2; A[-1] = 0          # the far end takes off what reaches it
    e = abs(A) ** 2 + abs(B) ** 2
    near = int(np.nonzero(deep > 1e-6 * deep.max())[0].min())
    return dict(RH=RH, kind=kind, inside=inside, sigma=sig, k0=k0, returned=float(flux), t_back=float(flux_t / max(flux, 1e-300)),
                t_law=t_pred, t_back_over_RH=float(flux_t / max(flux, 1e-300) / RH), t_law_over_RH=t_pred / RH, gap_law_mean=gap_pred,
                nearest_place_gap=float(r[near] - RH), early_back_before_half_time=float(early),
                share_with_sinE_below_grain=reach_grain, ever_inside_mirror_side=ever_in if inside else None,
                inside_at_end=float(e[:i_h].sum()) if inside else None, squares_plus_lost=float(e.sum() + lost), T_end=T_end)

def q3():
    res = []
    for kind in ('fixed-links', 'scaled'):
        for RH in (25, 50, 100, 200, 400):
            rr = light_profile(RH, kind); res.append(rr)
            print(json.dumps({k: (round(v, 6) if isinstance(v, float) else v) for k, v in rr.items()}), flush=True)
    for RH in (50, 200):
        rr = light_profile(RH, 'scaled', inside=True); res.append(rr)
        print(json.dumps({k: (round(v, 6) if isinstance(v, float) else v) for k, v in rr.items()}), flush=True)
    return res

# ---------------------------------------------------------------- Q4b: a body let go at rest at 2 RH
def body_fall(RH, m):
    r, u, N, Lr = profile_line(RH, length=4); n = len(r)
    wd = RH / 10; x0 = 2 * RH
    A = np.exp(-(r - x0) ** 2 / (4 * wd * wd)).astype(complex); B = A.copy(); nr = np.sqrt(np.sum(abs(A) ** 2 + abs(B) ** 2)); A /= nr; B /= nr
    cs = coins(N, Lr, m); E0 = m * NL_of_u(RH / x0)[0]
    # by hand (run 1236): turns where the band top max(sin mN, N/L) falls to sin E0
    top = np.maximum(np.sin(m * N), N / Lr); gap_law = float(r[np.argmax(top >= np.sin(E0))] - RH)  # first place from the horizon out where the top reaches sin E0
    T = int(60 * RH); best = (1e9, 0); mean_t = []
    for t in range(T):
        if t % 10 == 0:
            e = abs(A) ** 2 + abs(B) ** 2; mx = float((e * r).sum() / e.sum()); mean_t.append(mx)
            if mx < best[0]: best = (mx, t)
            if t > 200 and len(mean_t) > 3 and mean_t[-1] > x0 - 0.02 * RH and best[0] < x0 - 0.3 * RH: break
        A, B = tick(A, B, cs[t % 2])
    e = abs(A) ** 2 + abs(B) ** 2
    return dict(RH=RH, m=m, gap_mean_min=best[0] - RH, gap_law_band_top=gap_law, gap_1236_rule=float(8 * RH * np.sin(E0)),
                gap_over_RH=(best[0] - RH) / RH, tick_nearest=best[1], tick_back_at_top=t, squares=float(e.sum()))

def q4():
    res = []
    for RH, m in ((50, 0.05), (100, 0.05), (200, 0.05), (400, 0.05), (100, 0.2), (100, 0.02)):
        rr = body_fall(RH, m); res.append(rr)
        print(json.dumps({k: (round(v, 6) if isinstance(v, float) else v) for k, v in rr.items()}), flush=True)
    return res

if __name__ == '__main__':
    q = sys.argv[1]; res = {'q1': q1, 'q2': q2, 'q3': q3, 'q4': q4}[q]()
    if q == 'q1': print(json.dumps(res, indent=1))
    json.dump(res, open(OUT + q + '.json', 'w'), indent=1)
