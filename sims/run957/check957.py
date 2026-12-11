"""Numeric cross-check of Run 957 theorems on random states (numpy)."""
import numpy as np
rng = np.random.default_rng(957)
def chain(N, J):
    H = np.zeros((N, N), complex)
    for x in range(N-1): H[x, x+1] = H[x+1, x] = -J
    X = np.diag(np.arange(N, dtype=float)); return H, X, 1j*(H@X - X@H)
def rec(rho, blk, p):
    same = blk[:, None] == blk[None, :]
    return np.where(same, rho, (1-p)*rho)
N, J = 24, 0.7
H, X, V = chain(N, J)
A = rng.normal(size=(N, N)) + 1j*rng.normal(size=(N, N)); rho = A@A.conj().T; rho /= np.trace(rho)
tv = np.trace(V@rho); links = 2*J*np.array([rho[x+1, x].imag for x in range(N-1)])
print("T1", abs(tv - links.sum()), abs(tv.imag))
for B in (1, 2, 3, 5):
    blk = np.arange(N)//B
    for p in (0.3, 1.0):
        r = rec(rho, blk, p)
        edge = sum(links[x] for x in range(N-1) if (x+1) % B == 0)
        print(f"B={B} p={p} T2 {abs(np.diag(r)-np.diag(rho)).max():.1e} "
              f"T3 {abs(np.trace(V@r) - (links.sum() - p*edge)):.1e} "
              f"minEig {np.linalg.eigvalsh(r).min():.2e}")
# smooth packet: Gaussian, momentum k
M, B = 40, 4; n = M*B; Nn = n+1
H, X, V = chain(Nn, 1.0); x = np.arange(Nn)
for w in (5., 20., 60.):
    psi = np.exp(-(x-Nn/2)**2/(4*w**2) + 1j*0.8*x); psi /= np.linalg.norm(psi)
    rho = np.outer(psi, psi.conj()); j = 2*np.array([rho[i+1, i].imag for i in range(n)])
    T = j.sum(); E = sum(j[i] for i in range(n) if (i+1) % B == 0)
    W = sum(abs(j[i+1]-j[i]) for i in range(n-1) if (i+1) % B != 0)
    d = max(abs(j[i+1]-j[i]) for i in range(n-1))
    print(f"w={w}: |B*E-T|={abs(B*E-T):.2e} <= (B-1)W={(B-1)*W:.2e}; <= m B(B-1)d/2={M*B*(B-1)*d/2:.2e}; "
          f"retained/(1-1/B) at p=1: {(T-E)/((1-1/B)*T):.6f}")
# cube
n3, B = 5, 2; s = n3+1; idx = lambda a, b, c: (a*s + b)*s + c; N3 = s**3
H = np.zeros((N3, N3), complex)
for a in range(s):
    for b in range(s):
        for c in range(s):
            for d, (da, db, dc) in enumerate([(1,0,0),(0,1,0),(0,0,1)]):
                a2, b2, c2 = a+da, b+db, c+dc
                if max(a2, b2, c2) <= n3: H[idx(a,b,c), idx(a2,b2,c2)] = H[idx(a2,b2,c2), idx(a,b,c)] = -1.0
coords = np.array([[a, b, c] for a in range(s) for b in range(s) for c in range(s)])
A = rng.normal(size=(N3, N3)) + 1j*rng.normal(size=(N3, N3)); rho = A@A.conj().T; rho /= np.trace(rho)
blk = np.array([hash(tuple(q//B)) for q in coords])
for comp in range(3):
    Xc = np.diag(coords[:, comp].astype(float)); Vc = 1j*(H@Xc - Xc@H)
    keep = cut = 0.
    for i, q in enumerate(coords):
        if q[comp] < n3:
            q2 = q.copy(); q2[comp] += 1; jl = 2*rho[idx(*q2), i].imag
            if (q[comp]+1) % B == 0: cut += jl
            else: keep += jl
    r = rec(rho, blk, 0.6)
    print(f"cube c={comp}: T5 vel {abs(np.trace(Vc@rho)-(keep+cut)):.1e}  rec {abs(np.trace(Vc@r)-(keep+cut-0.6*cut)):.1e}")
