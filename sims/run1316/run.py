"""Run 1316: the moving clock of the map's own body (the walk cos E = cos th cos k), 27 Nov.
Plane-wave eigenvectors (exact, numpy double) and packets (computed). See lab_notes.md.
Step: A' = shift +1 of (c A - i s B), B' = shift -1 of (-i s A + c B), c = cos th, s = sin th (run 1234's step)."""
import json, numpy as np
from scipy.optimize import brentq

def Efun(th, k): return np.arccos(np.cos(th) * np.cos(k))
def vfun(th, k): return np.cos(th) * np.sin(k) / np.sin(Efun(th, k))

def plane(th, k):
    c, s = np.cos(th), np.sin(th)
    M = np.diag([np.exp(-1j*k), np.exp(1j*k)]) @ np.array([[c, -1j*s], [-1j*s, c]])
    E = Efun(th, k)
    w, V = np.linalg.eig(M)
    i = np.argmin(abs(w - np.exp(-1j*E)))
    a, b = V[:, i]; N = abs(a)**2 + abs(b)**2
    f, g = abs(a)**2/N, abs(b)**2/N
    v = vfun(th, k)
    # turned parts of one tick: from A into B is -i s a, from B into A is -i s b
    flip = (s**2*abs(a)**2 + s**2*abs(b)**2)/N
    meet = 2*(np.conj(a)*b).real/N
    return dict(th=th, k=k, E=E, v=v, phase=E - k*v, f=f, b=g, fmb=f-g, geo=2*np.sqrt(f*g), fb=f*g,
                flip=flip, meet=meet, meet_im=2*(np.conj(a)*b).imag/N)

def at_v(th, v):
    if v == 0: return plane(th, 0.0)
    if v >= np.cos(th): return None
    k = brentq(lambda q: vfun(th, q) - v, 1e-12, np.pi/2)
    return plane(th, k)

out = {'table': [], 'miss_map': [], 'packets': [], 'exact_checks': []}
vs = [0, .1, .2, .3, .4, .5, .6, .7, .8, .9]
for th in [0.05, 0.2, 0.5]:
    r0 = plane(th, 0.0)
    for v in vs:
        p = at_v(th, v)
        if p is None:
            out['table'].append(dict(th=th, v_target=v, note='above cos(th): no wave moves that fast')); continue
        root = np.sqrt(1 - p['v']**2)
        row = dict(th=th, v_target=v, k=p['k'], v=p['v'], root=root, one_minus_v=1-p['v'], one_minus_v2=1-p['v']**2,
                   phase_ratio=p['phase']/r0['phase'], flip_ratio=p['flip']/r0['flip'], meet_ratio=p['meet']/r0['meet'],
                   geo_ratio=p['geo']/r0['geo'], fb_ratio=p['fb']/r0['fb'], meet_over_geo=p['meet']/p['geo'],
                   fmb_minus_v=p['fmb']-p['v'], geo_minus_root=p['geo']-root, geo_minus_sinth_over_sinE=p['geo']-np.sin(th)/np.sin(p['E']),
                   phase_over_th_root=p['phase']/(th*root), meet_im=p['meet_im'])
        out['table'].append(row)
# miss map of the phase rate against th * root
for th in [0.05, 0.1, 0.2, 0.3, 0.5, 0.8, 1.0, 1.3]:
    for k in [0.025, 0.05, 0.1, 0.2, 0.4, 0.8, 1.2, 1.5]:
        p = plane(th, k); root = np.sqrt(1 - p['v']**2)
        out['miss_map'].append(dict(th=th, k=k, v=p['v'], phase=p['phase'], rel_miss_root=p['phase']/(th*root) - 1,
            rel_miss_sin=p['phase']/(np.sin(th)*root) - 1, rel_miss_1mv2=p['phase']/(th*(1-p['v']**2)) - 1,
            meet_over_root=p['meet']/root - 1))
# exact identities, many random settings (fixed seed)
rng = np.random.default_rng(1316)
mx = dict(geo=0, fmb=0, sinE=0)
for _ in range(2000):
    th = rng.uniform(0.01, 1.5); k = rng.uniform(0.01, 3.1)
    p = plane(th, k); root = np.sqrt(1 - p['v']**2)
    mx['geo'] = max(mx['geo'], abs(p['geo'] - root)); mx['fmb'] = max(mx['fmb'], abs(p['fmb'] - p['v']))
    mx['sinE'] = max(mx['sinE'], abs(root - np.sin(th)/np.sin(p['E'])))
out['exact_checks'] = dict(max_abs_geo_minus_root=mx['geo'], max_abs_fmb_minus_v=mx['fmb'], max_abs_root_minus_sinth_over_sinE=mx['sinE'], n=2000, seed=1316)

# packets
def packet(th, k, Nsite=6000, w=80.0, T=300):
    c, s = np.cos(th), np.sin(th)
    x = np.arange(Nsite).astype(float); x0 = Nsite/2
    E = Efun(th, k)
    M = np.diag([np.exp(-1j*k), np.exp(1j*k)]) @ np.array([[c, -1j*s], [-1j*s, c]])
    ww, V = np.linalg.eig(M); i = np.argmin(abs(ww - np.exp(-1j*E))); a, b = V[:, i]; nn = np.sqrt(abs(a)**2 + abs(b)**2); a, b = a/nn, b/nn
    env = np.exp(-(x - x0)**2/(4*w*w))*np.exp(1j*k*x)
    A = a*env; B = b*env; nrm = np.sqrt((abs(A)**2 + abs(B)**2).sum()); A /= nrm; B /= nrm
    cen, ph, meets, flips, fs, bs = [], [], [], [], [], []
    for t in range(T + 1):
        d = abs(A)**2 + abs(B)**2; tot = d.sum(); xc = (d*x).sum()/tot
        # local carrier phase at the site nearest the centre, de-rotated by the carrier's k x
        j = int(round(xc)); sl = slice(j-3, j+4)
        # overlap-based phase of A at centre: remove k x, so arg ~ -E t + const
        ph.append(np.angle((A[sl]*np.exp(-1j*k*x[sl])).sum()) + k*xc)
        cen.append(xc)
        meets.append(2*(np.conj(A)*B).real.sum()/tot); fs.append((abs(A)**2).sum()/tot); bs.append((abs(B)**2).sum()/tot)
        # share turned this tick: squares of the turned parts
        flips.append((s**2*(abs(A)**2 + abs(B)**2)).sum()/tot)
        A2 = c*A - 1j*s*B; B2 = -1j*s*A + c*B; A = np.roll(A2, 1); B = np.roll(B2, -1)
    t = np.arange(T + 1); cen = np.array(cen); ph = np.unwrap(np.array(ph))
    vm = np.polyfit(t, cen, 1)[0]; pr = -np.polyfit(t, ph, 1)[0]
    f, bb = np.mean(fs), np.mean(bs)
    return dict(th=th, k=k, v_exact=float(vfun(th, k)), v_meas=float(vm), phase_meas=float(pr), phase_exact=float(E - k*vfun(th, k)),
                meet_meas=float(np.mean(meets)), flip_meas=float(np.mean(flips)), geo_meas=float(2*np.sqrt(f*bb)), root_exact=float(np.sqrt(1 - vfun(th, k)**2)),
                meet_exact=plane(th, k)['meet'])
for th in [0.05, 0.2, 0.5]:
    for v in [0.3, 0.6, 0.85]:
        if v < np.cos(th):
            k = brentq(lambda q: vfun(th, q) - v, 1e-9, np.pi/2)
            out['packets'].append(packet(th, k))
json.dump(out, open('<local-path>', 'w'), indent=1, default=float)
print('exact checks', out['exact_checks'])
for r in out['table']:
    if 'note' in r: print(r['th'], r['v_target'], r['note']); continue
    print(f"th={r['th']:.2f} v={r['v']:.3f} k={r['k']:.3f} root={r['root']:.4f} | phase/rest={r['phase_ratio']:.4f} flip/rest={r['flip_ratio']:.4f} meet/rest={r['meet_ratio']:.4f} geo={r['geo_ratio']:.4f} fb/rest={r['fb_ratio']:.4f} (1-v2={r['one_minus_v2']:.4f}) meet/geo={r['meet_over_geo']:.4f}")
print('miss map: th k v  phase/(th root)-1   phase/(sin th root)-1  phase/(th(1-v2))-1  meet/root-1')
for r in out['miss_map']: print(f"{r['th']:.2f} {r['k']:.3f} {r['v']:.3f}  {r['rel_miss_root']:+.4f}  {r['rel_miss_sin']:+.4f}  {r['rel_miss_1mv2']:+.4f}  {r['meet_over_root']:+.4f}")
print('packets')
for r in out['packets']: print({k: (round(v, 5) if isinstance(v, float) else v) for k, v in r.items()})

# second part (added after seeing the miss map flat in th): meeting = cos k * sin th / sin E ?
rng = np.random.default_rng(13161)
m1 = m2 = 0
for _ in range(2000):
    th = rng.uniform(0.01, 1.5); k = rng.uniform(0.01, 3.1)
    p = plane(th, k)
    m1 = max(m1, abs(p['meet'] - np.cos(k)*np.sin(th)/np.sin(p['E'])))
    m2 = max(m2, abs(p['meet_im'] - np.sin(k)*np.sin(th)/np.sin(p['E'])))
print('meeting = cos k sin th/sin E: max abs miss', m1, ' imaginary part = sin k sin th / sin E: max abs miss', m2, '(2000 draws, seed 13161)')
out['meeting_closed_form'] = dict(max_abs_miss_re=m1, max_abs_miss_im=m2, n=2000, seed=13161)
json.dump(out, open('<local-path>', 'w'), indent=1, default=float)
