"""Run 1472: an absorbing (marking) slab, axis face and body-diagonal face. Batch of 4 inner settings."""
import json, sys, itertools
import numpy as np
sys.path.insert(0, '../run1471')
from lib import UP, DN
N = 72; MU = 0.3; K0 = 0.35; SIG = 5.0; SLAB = 18
ax_of = {0: 1, 1: 2, 2: 3}     # batch axis first
def ap(M, d):
    o = np.empty_like(d)
    o[..., 0] = M[0, 0]*d[..., 0] + M[0, 1]*d[..., 1]; o[..., 1] = M[1, 0]*d[..., 0] + M[1, 1]*d[..., 1]
    return o
def move(ax, psi):       # UP + DN = 1: roll(-1) + UP (roll(+1) - roll(-1))
    a = ax_of[ax]; m = np.roll(psi, -1, a); return m + ap(UP[ax], np.roll(psi, 1, a) - m)
def moveinv(ax, psi):
    a = ax_of[ax]; m = np.roll(psi, 1, a); return m + ap(UP[ax], np.roll(psi, -1, a) - m)
def step(s, P1, P2):
    for ax in ((2, 1, 0) if s > 0 else (0, 1, 2)): P1 = move(ax, P1)
    for ax in ((0, 1, 2) if s > 0 else (2, 1, 0)): P2 = moveinv(ax, P2)
    c, sn = np.cos(MU), np.sin(MU)
    return c*P1 - sn*P2, sn*P1 + c*P2
g = np.arange(N); X, Y, Z = np.meshgrid(g, g, g, indexing='ij')
fr = 2*np.pi*np.fft.fftfreq(N); PX, PY, PZ = np.meshgrid(fr, fr, fr, indexing='ij')
def branch_packets(s, w, kvec, centre):
    """four packets: Gaussian * plane wave * basis spinor, projected on the branch w (w=+: phase e^{-iE} a tick)."""
    d = [((A - c + N//2) % N) - N//2 for A, c in zip((X, Y, Z), centre)]
    env = np.exp(-(d[0]**2 + d[1]**2 + d[2]**2)/(2*SIG**2))*np.exp(1j*(kvec[0]*d[0] + kvec[1]*d[1] + kvec[2]*d[2]))
    ek = np.fft.fftn(env)
    M = [UP[k][None, None, None]*np.exp(-1j*p)[..., None, None] + DN[k][None, None, None]*np.exp(1j*p)[..., None, None]
         for k, p in enumerate((PX, PY, PZ))]
    wq = M[0] @ M[1] @ M[2] if s > 0 else M[2] @ M[1] @ M[0]
    wi = np.conj(np.swapaxes(wq, -1, -2))
    U = np.zeros((N, N, N, 4, 4), complex)
    c, sn = np.cos(MU), np.sin(MU)
    U[..., :2, :2] = c*wq; U[..., :2, 2:] = -sn*wi; U[..., 2:, :2] = sn*wq; U[..., 2:, 2:] = c*wi
    r = 0.5*np.trace(wq, axis1=-2, axis2=-1).real
    E = np.arccos(np.clip(c*r, -1, 1))
    h = 1j*(U - np.conj(np.swapaxes(U, -1, -2)))/(2*np.sin(E))[..., None, None]
    Pr = (np.eye(4) + w*h)/2
    out = []
    for i in range(4):
        vk = Pr[..., :, i]*ek[..., None]                       # momentum-space amounts, 4 comps
        v = np.fft.ifftn(vk, axes=(0, 1, 2))
        out.append(v)
    V = np.stack(out)                                          # (4, N, N, N, 4)
    return V[..., :2].copy(), V[..., 2:].copy(), float(np.mean(E.flat[0]))
def run_case(face, s, w, ksign, T):
    if face == 'axis':
        u = Z; n = np.array([0, 0, 1.]); centre = (N//2, N//2, SLAB + 27)
    else:
        u = (X + Y + Z) % N; n = np.ones(3)/np.sqrt(3); centre = (N//2 + 1, N//2 + 1, (SLAB + 27 - 2*(N//2 + 1)) % N)
    free = (u >= SLAB)[None, ..., None]
    P1, P2, _ = branch_packets(s, w, ksign*K0*n, centre)
    nrm = lambda: float((np.abs(P1)**2).sum() + (np.abs(P2)**2).sum())
    P1 = P1*free; P2 = P2*free
    n0 = nrm(); hist = [1.0]
    # mean position in u (unwrapped about the centre) to see which way it goes
    uc = ((u - (SLAB + 27) + N//2) % N) - N//2
    def umean(): d = (np.abs(P1)**2).sum(axis=(0, 4)) + (np.abs(P2)**2).sum(axis=(0, 4)); return float((d*uc).sum()/d.sum())
    u0 = umean()
    for t in range(T):
        P1, P2 = step(s, P1, P2); 
        if t == 4: u5 = umean()
        P1 = P1*free; P2 = P2*free
        hist.append(nrm()/n0)
    return dict(B=hist[-1], drift_last5=hist[-6] - hist[-1], velocity_u=(u5 - u0)/5, hist=[round(x, 6) for x in hist[::5]])
out = {}
for face, T in (('diagonal', 72), ('axis', 80)):
    res = {}
    for s, w, ks in itertools.product((1, -1), repeat=3):
        if face == 'axis' and w == -1 and not (s == 1 and ks == 1): continue
        r = run_case(face, s, w, ks, T)
        res[f's={s:+d} w={w:+d} k={ks:+d}'] = r
        print(face, f's={s:+d} w={w:+d} k={ks:+d}', 'B=%.8f' % r['B'], 'drift %.2e' % r['drift_last5'], 'v_u %.4f' % r['velocity_u'], flush=True)
    out[face] = res
json.dump(out, open('results.json', 'w'), indent=1)
