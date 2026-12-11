"""Run 1474: normal incidence on a marking face, exact line reduction. u = z (axis) or x + y + z (diagonal)."""
import json, sys, itertools
import numpy as np
sys.path.insert(0, '../run1471')
from lib import UP, DN
N = 4096; MU = 0.3; SIG = 40.0; D = 600; C0 = N//2
def ap(M, d): return d @ M.T
def mv(k, psi, inv=False):
    sgn = -1 if inv else 1
    return ap(UP[k], np.roll(psi, sgn, 1)) + ap(DN[k], np.roll(psi, -sgn, 1))
def step(face, s, P1, P2):
    axes = (2, 1, 0) if s > 0 else (0, 1, 2)
    if face == 'axis': axes = (2,)
    for k in axes: P1 = mv(k, P1)
    for k in axes[::-1]: P2 = mv(k, P2, inv=True)
    c, sn = np.cos(MU), np.sin(MU)
    return c*P1 - sn*P2, sn*P1 + c*P2
u = np.arange(N); du = u - C0; free = (np.abs(du) <= D)[None, :, None]
fr = 2*np.pi*np.fft.fftfreq(N)
def packets(face, s, w, K):
    env = np.exp(-du**2/(2*SIG**2))*np.exp(1j*K*du); ek = np.fft.fft(env)
    M = [UP[k][None]*np.exp(-1j*fr)[:, None, None] + DN[k][None]*np.exp(1j*fr)[:, None, None] for k in range(3)]
    if face == 'axis': wq = M[2]
    else: wq = M[0] @ M[1] @ M[2] if s > 0 else M[2] @ M[1] @ M[0]
    wi = np.conj(np.swapaxes(wq, -1, -2)); c, sn = np.cos(MU), np.sin(MU)
    U = np.zeros((N, 4, 4), complex)
    U[:, :2, :2] = c*wq; U[:, :2, 2:] = -sn*wi; U[:, 2:, :2] = sn*wq; U[:, 2:, 2:] = c*wi
    r = 0.5*np.trace(wq, axis1=-2, axis2=-1).real; E = np.arccos(np.clip(c*r, -1, 1))
    h = 1j*(U - np.conj(np.swapaxes(U, -1, -2)))/(2*np.sin(E))[:, None, None]
    Pr = (np.eye(4) + w*h)/2
    V = np.stack([np.fft.ifft(Pr[:, :, i]*ek[:, None], axis=0) for i in range(4)])     # (4, N, 4)
    return V[..., :2].copy(), V[..., 2:].copy()
def run(face, s, w, K, T=3000):
    P1, P2 = packets(face, s, w, K); P1 = P1*free; P2 = P2*free
    nrm = lambda: float((np.abs(P1)**2).sum() + (np.abs(P2)**2).sum()); n0 = nrm(); hist = {}
    def um(): d = (np.abs(P1)**2).sum(axis=(0, 2)) + (np.abs(P2)**2).sum(axis=(0, 2)); return float((d*du).sum()/d.sum())
    u0 = um()
    for t in range(1, T + 1):
        P1, P2 = step(face, s, P1, P2)
        if t == 20: v = (um() - u0)/20
        P1 = P1*free; P2 = P2*free
        if t in (300, 600, 1000, 1500, 2000, 2500, 3000): hist[t] = nrm()/n0
    return dict(B=hist[3000], hist=hist, v_u=v)
out = {}
for face in ('axis', 'diagonal'):
    for K in (0.2, 0.1):
        res = {}
        for s, w, ks in itertools.product((1, -1), repeat=3):
            r = run(face, s, w, ks*K); res[f's={s:+d} w={w:+d} k={ks:+d}'] = r
            print(face, K, f's={s:+d} w={w:+d} k={ks:+d}', 'B=%.10f' % r['B'], 'B1500=%.10f' % r['hist'][1500], 'B600=%.6f' % r['hist'][600], 'v_u=%.5f' % r['v_u'], flush=True)
        out[f'{face} K={K}'] = res
json.dump(out, open('results.json', 'w'), indent=1)
