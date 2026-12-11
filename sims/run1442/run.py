"""Run 1442: the cost of the first-order term -2xyz to a body (BOT-339)."""
import json, sys
import numpy as np
sys.path.insert(0, '../run1283')
from lib import qm, Lmat
out = {}
def r_of(p): 
    c = np.cos(p); s = np.sin(p); return c[..., 0]*c[..., 1]*c[..., 2] + s[..., 0]*s[..., 1]*s[..., 2]
def E_of(p, mu):
    return np.arccos(np.clip(np.cos(mu)*r_of(p), -1, 1))   # the branch of cos E = cos mu * r (first run used arcsin: wrong branch where r < 0; slip)
def grad(p, mu, h=1e-5):
    g = np.zeros(p.shape)
    for j in range(3):
        e = np.zeros(3); e[j] = h
        g[..., j] = (E_of(p + e, mu) - E_of(p - e, mu))/(2*h)
    return g
dirs = {'body diagonal': np.ones(3)/np.sqrt(3), 'generic': np.array([0.48, 0.6, 0.64]), 'face diagonal': np.array([1, 1, 0])/np.sqrt(2), 'axis': np.array([1., 0, 0])}
# 1 odd part
t1 = []
for mu in (0.1, 0.4, 0.8, 1.2):
    for k in (0.02, 0.05, 0.1, 0.2, 0.3):
        for nm in ('body diagonal', 'generic'):
            p = k*dirs[nm]; odd = (E_of(p, mu) - E_of(-p, mu))/2; pred = -np.prod(p)/np.tan(mu)
            kin = (E_of(p, mu) + E_of(-p, mu))/2 - mu
            t1.append({'mu': mu, 'k': k, 'dir': nm, 'odd_part': float(odd), 'odd_over_pred': float(odd/pred), 'kinetic_over_k2_2tan': float(kin/(k*k/(2*np.tan(mu)))),
                       'odd_over_kinetic': float(odd/kin), 'minus_2xyz_over_k2': float(-2*np.prod(p)/k**2)})
out['odd_part'] = t1
for r in t1:
    if r['k'] in (0.02, 0.1, 0.3) and r['dir'] == 'body diagonal': print(r)
# 2 sideways velocity on a face diagonal: fixed k and fixed speed
t2 = []
for mu in (0.1, 0.4, 0.8, 1.2):
    for k in (0.02, 0.1):
        p = k*dirs['face diagonal']; v = grad(p, mu)
        t2.append({'mu': mu, 'k': k, 'vz_over_v': float(v[2]/np.linalg.norm(v)), 'pred_minus_k_over_2': -k/2, 'speed': float(np.linalg.norm(v))})
    for sp_ in (0.02,):
        k = sp_*np.tan(mu); p = k*dirs['face diagonal']; v = grad(p, mu)
        t2.append({'mu': mu, 'fixed_speed': sp_, 'k': float(k), 'vz_over_v': float(v[2]/np.linalg.norm(v)), 'pred_minus_v_tan_mu_over_2': float(-sp_*np.tan(mu)/2),
                   'body_diag_odd_over_kin': float(((E_of(k*dirs['body diagonal'], mu) - E_of(-k*dirs['body diagonal'], mu))/2)/((E_of(k*dirs['body diagonal'], mu) + E_of(-k*dirs['body diagonal'], mu))/2 - mu)),
                   'pred_ratio': float(-2*sp_*np.tan(mu)/(3*np.sqrt(3)))})
out['sideways'] = t2
for r in t2: print(r)
# 3 packets: weights in momentum on a grid, positive branch
g = np.linspace(-1.0, 1.0, 81); PX, PY, PZ = np.meshgrid(g, g, g, indexing='ij'); Pg = np.stack([PX, PY, PZ], -1)
def packet(kind, s_long, s_short):
    if kind == 'round': q = (PX**2 + PY**2 + PZ**2)/s_long**2
    elif kind == 'squeezed along x=y': q = ((PX + PY)**2/2)/s_long**2 + ((PX - PY)**2/2 + PZ**2)/s_short**2
    elif kind == 'squeezed along x=-y': q = ((PX - PY)**2/2)/s_long**2 + ((PX + PY)**2/2 + PZ**2)/s_short**2
    elif kind == 'squeezed along x': q = PX**2/s_long**2 + (PY**2 + PZ**2)/s_short**2
    elif kind == 'squeezed along the body diagonal': 
        l = (PX + PY + PZ)/np.sqrt(3); q = l**2/s_long**2 + (PX**2 + PY**2 + PZ**2 - l**2)/s_short**2
    w = np.exp(-q/2); return w/w.sum()
t3 = []
for mu in (0.4, 0.8):
    for kind, sl, ss in (('round', 0.1, 0.1), ('squeezed along x', 0.15, 0.05), ('squeezed along x=y', 0.15, 0.05), ('squeezed along x=-y', 0.15, 0.05),
                         ('squeezed along x=y', 0.08, 0.04), ('squeezed along x=y', 0.25, 0.1), ('squeezed along the body diagonal', 0.15, 0.05)):
        w = packet(kind, sl, ss); v = grad(Pg, mu)
        mv = (w[..., None]*v).sum((0, 1, 2))
        cov = np.array([(w*PY*PZ).sum(), (w*PX*PZ).sum(), (w*PX*PY).sum()])
        t3.append({'mu': mu, 'packet': kind, 'widths': [sl, ss], 'mean_velocity': [float(a) for a in mv], 'pred_minus_cov_over_tan': [float(a) for a in -cov/np.tan(mu)],
                   'mean_p': [float((w*c).sum()) for c in (PX, PY, PZ)]})
        print(t3[-1])
out['packets'] = t3
# 4 one packet in places
Ng, T, mu = 64, 40, 0.8
kk = 2*np.pi*np.fft.fftfreq(Ng); KX, KY, KZ = np.meshgrid(kk, kk, kk, indexing='ij'); K = np.stack([KX, KY, KZ], -1)
def Lq(c0, c1, c2, c3):   # left mult matrices batched: quaternion comps arrays -> (...,2,2) complex, chi = a + j b
    M = np.zeros(c0.shape + (2, 2), complex)
    M[..., 0, 0] = c0 + 1j*c1; M[..., 0, 1] = -c2 - 1j*c3; M[..., 1, 0] = c2 - 1j*c3; M[..., 1, 1] = c0 - 1j*c1
    return M
z0 = np.zeros_like(KX)
# check Lq against lib.Lmat
t = np.array([0.3, -0.2, 0.5, 0.7]); assert np.abs(Lq(*[np.array(v) for v in t]) - Lmat(t)).max() < 1e-14
QX = Lq(np.cos(KX), -np.sin(KX), z0, z0); QY = Lq(np.cos(KY), z0, -np.sin(KY), z0); QZ = Lq(np.cos(KZ), z0, z0, -np.sin(KZ))
Wm = QX @ QY @ QZ; Ws = np.conj(np.swapaxes(Wm, -1, -2))
U = np.zeros(KX.shape + (4, 4), complex)
U[..., :2, :2] = np.cos(mu)*Wm; U[..., :2, 2:] = -np.sin(mu)*Ws; U[..., 2:, :2] = np.sin(mu)*Wm; U[..., 2:, 2:] = np.cos(mu)*Ws
Ek = E_of(K, mu)
sl, ss = 0.20, 0.08
q = ((KX + KY)**2/2)/sl**2 + ((KX - KY)**2/2 + KZ**2)/ss**2
amp = np.exp(-q/4)
res4 = {}
for branch, sgn in (('branch exp(-iE)', -1), ('branch exp(+iE)', +1)):
    lam = np.exp(1j*sgn*Ek)[..., None, None]; lam2 = np.conj(lam)
    Pr = (U - lam2*np.eye(4))/(lam - lam2 + 1e-300)       # projector on the eigenvalue lam (U has two eigenvalues exp(+-iE))
    seed = np.array([1, 0.3, 0.2 + 0.1j, 0.5j])
    psi = Pr @ seed; psi = psi/np.sqrt((np.abs(psi)**2).sum(-1))[..., None]*amp[..., None]   # weight exactly amp^2: even in p
    psi /= np.sqrt((np.abs(psi)**2).sum())
    def centre(ph):
        xs = np.fft.ifftn(ph, axes=(0, 1, 2)); d = (np.abs(xs)**2).sum(-1); d /= d.sum()
        co = np.fft.fftfreq(Ng)*Ng
        CX, CY, CZ = np.meshgrid(co, co, co, indexing='ij')
        pk = np.unravel_index(np.argmax(d), d.shape)
        return np.array([(d*CX).sum(), (d*CY).sum(), (d*CZ).sum()]), [int(co[i]) for i in pk], float(d[0, 0, 0]), d
    c0, pk0, d00, _ = centre(psi)
    psiT = psi*np.exp(1j*sgn*Ek*T)[..., None]
    chk = psi.copy()
    for _ in range(3): chk = (U @ chk[..., None])[..., 0]
    chk_err = float(np.abs(chk - psi*np.exp(1j*sgn*Ek*3)[..., None]).max())
    cT, pkT, d00T, dT = centre(psiT)
    w = (np.abs(psi)**2).sum(-1); vmean = (w[..., None]*grad(K, mu)).sum((0, 1, 2))*(-sgn)
    res4[branch] = {'centre_start': [float(a) for a in c0], 'centre_after_T': [float(a) for a in cT], 'T': T, 'drift_per_tick': [float(a) for a in (cT - c0)/T],
                    'law_averaged_velocity': [float(a) for a in vmean], 'minus_cov_over_tan': float(vmean[2]*0 - (w*KX*KY).sum()/np.tan(mu)),
                    'peak_place_start': pk0, 'peak_place_after_T': pkT, 'density_at_origin_start_after': [d00, d00T], 'projector_step_check': chk_err,
                    'density_single_places_after_T': {str(pl): float(dT[pl]) for pl in [(0, 0, 0), (0, 0, 1), (0, 0, -1), (0, 0, 2), (0, 0, -2), (0, 0, 3), (0, 0, -3)]}}
    print(branch, res4[branch])
out['places'] = res4
# 5 pair
t5 = []
for mu in (0.4, 0.8):
    for Pn in (0.1, 0.2):
        P = Pn*dirs['body diagonal']
        one = lambda p: (E_of(p, mu) - E_of(-p, mu))/2
        pair_odd = 2*one(P/2); kin_pair = (E_of(P/2, mu) + E_of(-P/2, mu)) - 2*mu
        single_odd = one(P); kin_single = (E_of(P, mu) + E_of(-P, mu))/2 - mu
        t5.append({'mu': mu, 'P': Pn, 'pair_odd_over_kin': float(pair_odd/kin_pair), 'single_odd_over_kin': float(single_odd/kin_single),
                   'pair_odd_over_pred': float(pair_odd/(-np.prod(P)/(4*np.tan(mu))))})
out['pair'] = t5
for r in t5: print(r)
json.dump(out, open('results.json', 'w'), indent=1)
