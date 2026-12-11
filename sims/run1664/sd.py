"""Run 1664 T3: spectral dimension d_s(sigma) = -2 dln P/dln sigma for
 cl3 : classical count walk on the BCC eight links (back 9/16, others 1/16), return to the start place, any link
 cl4 : same coin on the event lattice Z^4 (steps +-n_i, i = 1..4): the lattice's time as a fourth direction (my construction, Euclidean)
 net : unitary net tick  Rev D(k) S8 (2 moving, 6 flat bands)
 Vst : unitary V* tick (left turn), pair + six at c, two flat bands (phase 0, pi)
 Um  : the body U_m = exp(-i m X) (V_L + V_R) (16 comps), m = 0.3
 hk  : heat kernel of w_s(k)^2 and theta(k)^2 (Euclideanised free wave operator, no walker)
Usage: python sd.py <name> <N> <sigmax>
Return probability for the unitary walks: P(sigma) = (1/n) sum_{ij} |A_ji(sigma)|^2, A = BZ mean of U(k)^sigma, i.e. the total
probability at the START PLACE (all link components), averaged over the start component.
"""
import sys, json, numpy as np, time
sys.path.insert(0, '<local-path>')
import importlib.util
spec = importlib.util.spec_from_file_location('lib53', '<local-path>'); m_ = importlib.util.module_from_spec(spec); spec.loader.exec_module(m_)
L, R, order, S8, Rev = m_.L, m_.R, m_.order, m_.S8, m_.Rev
name = sys.argv[1]; N = int(sys.argv[2]); SMAX = int(sys.argv[3])
OUTF = f'<local-path>'
t0 = time.time()

def Fa(ka, G, a):                       # (K,4,4): cos(k/2) - sin(k/2) G_a
    c = np.cos(ka/2)[:, None, None]; s = np.sin(ka/2)[:, None, None]
    return c*np.eye(4)[None] - s*G[a][None]
def blkK(A, B):
    K = A.shape[0]; M = np.zeros((K, 8, 8), complex); M[:, :4, :4] = A; M[:, 4:, 4:] = B; return M
def Vtick(k, G):
    A = Fa(k[:, 2], G, 2) @ Fa(k[:, 1], G, 1) @ Fa(k[:, 0], G, 0)
    B = Fa(k[:, 0], G, 0) @ Fa(k[:, 1], G, 1) @ Fa(k[:, 2], G, 2)
    return Rev[None] @ blkK(A, B) @ S8[None]
def Ntick(k):
    t = np.array(order, float)               # (8,3)
    d = np.exp(0.5j*(k@t.T))
    M = np.zeros((k.shape[0], 8, 8), complex); M[:, range(8), range(8)] = d
    return Rev[None] @ M @ S8[None]
T1 = np.load('<local-path>')
def Umtick(k, m):
    VLk = Vtick(k, L); VRk = Vtick(k, R)
    U0 = np.zeros((k.shape[0], 16, 16), complex); U0[:, :8, :8] = VLk; U0[:, 8:, 8:] = VRk
    X = np.zeros((16, 16), complex); X[:8, 8:] = T1.T; X[8:, :8] = T1
    Mm = np.cos(m)*np.eye(16) - 1j*np.sin(m)*X
    return Mm[None] @ U0

def kgrid_slices(N, lo, hi, dim=3):
    ks = lo + (hi-lo)*np.arange(N)/N
    return ks

def run_unitary(builder, n, N, SMAX):
    ks = kgrid_slices(N, -2*np.pi, 2*np.pi)
    A = np.zeros((SMAX+1, n, n), complex)
    Y, Zg = np.meshgrid(ks, ks, indexing='ij')
    for ix, kx in enumerate(ks):
        k = np.stack([np.full(Y.size, kx), Y.ravel(), Zg.ravel()], axis=1)
        U = builder(k); P = np.broadcast_to(np.eye(n, dtype=complex), U.shape).copy()
        A[0] += P.sum(0)
        for s in range(1, SMAX+1):
            P = U @ P
            A[s] += P.sum(0)
        if ix % 8 == 0: print(name, 'slice', ix, N, round(time.time()-t0), flush=True)
    A /= N**3
    Pr = np.array([(np.abs(A[s])**2).sum()/n for s in range(SMAX+1)])
    return Pr, A

def run_classical(dim, N, SMAX):
    if dim == 3:
        S = np.array(order, float)/2.0
        lo, hi = -2*np.pi, 2*np.pi
        rev = [ (j+4) % 8 for j in range(8)]    # order = fl + negatives
    else:
        S = np.vstack([np.eye(4), -np.eye(4)]); lo, hi = -np.pi, np.pi
        rev = [(j+4) % 8 for j in range(8)]
    T = np.full((8, 8), 1/16.)
    for i in range(8): T[rev[i], i] = 9/16.      # from state i (last displacement s_i) next displacement j: back = rev
    assert np.allclose(T.sum(0), 1)
    ks = lo + (hi-lo)*np.arange(N)/N
    Pr = np.zeros(SMAX+1); Pr[0] = 1.0
    if dim == 3:
        Y, Zg = np.meshgrid(ks, ks, indexing='ij')
        for ix, kx in enumerate(ks):
            k = np.stack([np.full(Y.size, kx), Y.ravel(), Zg.ravel()], axis=1)
            ph = np.exp(1j*(k@S.T))                 # (K,8): hop j
            v = np.ones((k.shape[0], 8), complex)    # start: all link states, summed
            for s in range(1, SMAX+1):
                v = ph*(v@T.T)                       # new_j = ph_j sum_i T_ji v_i
                Pr[s] += v.sum().real
            if ix % 8 == 0: print(name, 'slice', ix, round(time.time()-t0), flush=True)
        Pr /= (N**3*8); Pr[0] = 1.0
    else:
        g = np.meshgrid(ks, ks, indexing='ij')
        for ix, kx in enumerate(ks):
            k = np.stack([np.full(g[0].size, kx), g[0].ravel(), g[1].ravel(), np.zeros(g[0].size)], axis=1)
            # fourth axis loop inside to save memory
            for l4 in ks:
                k[:, 3] = l4
                ph = np.exp(1j*(k@S.T)); v = np.ones((k.shape[0], 8), complex)
                for s in range(1, SMAX+1):
                    v = ph*(v@T.T); Pr[s] += v.sum().real
            if ix % 4 == 0: print(name, 'slice', ix, round(time.time()-t0), flush=True)
        Pr /= (N**4*8); Pr[0] = 1.0
    return Pr

if name == 'cl3':
    Pr = run_classical(3, N, SMAX); res = dict(P=Pr.tolist())
elif name == 'cl4':
    Pr = run_classical(4, N, SMAX); res = dict(P=Pr.tolist())
elif name == 'net':
    Pr, A = run_unitary(Ntick, 8, N, SMAX); res = dict(P=Pr.tolist())
elif name == 'Vst':
    Pr, A = run_unitary(lambda k: Vtick(k, L), 8, N, SMAX); res = dict(P=Pr.tolist())
elif name == 'Um':
    Pr, A = run_unitary(lambda k: Umtick(k, 0.3), 16, N, SMAX); res = dict(P=Pr.tolist())
elif name == 'hk':
    ks = -2*np.pi + 4*np.pi*np.arange(N)/N
    g = np.meshgrid(ks, ks, ks, indexing='ij'); k = np.stack([a.ravel() for a in g], 1)
    ws = np.arccos(np.prod(np.cos(k/2), 1)); th = 0.5*np.arccos(np.clip(np.prod(np.cos(k), 1), -1, 1))
    sig = np.unique(np.round(np.logspace(-1.5, 3.3, 200), 4))
    res = dict(sigma=sig.tolist(), Kws=[float(np.exp(-s*ws**2).mean()) for s in sig], Kth=[float(np.exp(-s*th**2).mean()) for s in sig])
if name in ('net','Vst','Um'): np.save(f'<local-path>', A)
res['N'] = N; res['SMAX'] = SMAX; res['time'] = time.time()-t0
json.dump(res, open(OUTF, 'w'))
print('done', name, time.time()-t0)
