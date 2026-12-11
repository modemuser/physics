"""Run 1784 candidate 1: the balance of steady counts on E10's roots in the box |L| + |f| <= K (K = 1, 2, 3).
A: mean over the roots of the box that meet (inner product -1). Ticks t1 = s10 o day9, t2 = T10 (hub nine, then s10), as maps of
roots; a count carried out of the box is lost. Rules ii-a c = A Tk c + s, ii-b c = Tk A c + s. Sources: S3 mean-free (copies 1-3)
times z^n on the stack roots (alpha, 0, n) of the box (s1), plus its s10 image on (alpha, n, 0) (s2); z = e^{2i/3}.
Reading: the count at (h, 0, 0), complex / modulus / real. Output box_K<K>.json, box_output_K<K>.txt."""
import sys, json, time, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as spl
from e10 import *
from evalc import evaluate, report
K = int(sys.argv[1]); Z = np.exp(2j/3)
t0 = time.time()
C10 = cartan(10)
# E8 vectors by square
def vecs_of_square(m):
    if m == 0: return [np.zeros(8, dtype=np.int64)]
    if m == 2: return [np.array(r) for r in R]
    S = set()
    tgt = {4: 0, 6: 1}[m]
    for a in R:
        for b in R:
            if pair8(a, b) == tgt: S.add(tuple(x + y for x, y in zip(a, b)))
    return [np.array(s) for s in S]
need = sorted({2 + 2*L*f for L in range(-K, K+1) for f in range(-K, K+1) if abs(L) + abs(f) <= K and 2 + 2*L*f >= 0})
XS = {m: vecs_of_square(m) for m in need}
print("E8 vectors by square:", {m: len(v) for m, v in XS.items()}, flush=True)
assert all(len(XS[m]) == {0: 1, 2: 240, 4: 2160, 6: 6720}[m] for m in XS)
ROOTS = []
for L in range(-K, K+1):
    for f in range(-K, K+1):
        if abs(L) + abs(f) > K or 2 + 2*L*f < 0: continue
        for x in XS[2 + 2*L*f]: ROOTS.append(vec(x, L, f))
V = np.array(ROOTS, dtype=np.int64); N = len(V); key = {tuple(v): i for i, v in enumerate(V)}
print(f"K = {K}: {N} roots", flush=True)
assert (np.einsum('ij,jk,ik->i', V, C10, V) == 2).all()
# adjacency
VC = (V @ C10).astype(np.int32); VT = V.T.astype(np.int32).copy(); blocks = []
for s in range(0, N, 1000):
    G = VC[s:s+1000] @ VT; r, c = np.nonzero(G == -1)
    blocks.append(sp.csr_matrix((np.ones(len(r), dtype=np.float32), (r.astype(np.int32), c.astype(np.int32))), shape=(min(1000, N - s), N)))
ADJ = sp.vstack(blocks, format='csr'); del blocks; deg = np.asarray(ADJ.sum(1)).ravel().astype(float)
rows = np.zeros(ADJ.nnz)
print(f"meetings: {ADJ.nnz} ordered pairs; degree min {deg.min():.0f} max {deg.max():.0f}", flush=True)
A = sp.diags(1/deg) @ ADJ
def tick_perm(M):
    img = V @ M.T; r = []; c = []
    for i, w in enumerate(img):
        j = key.get(tuple(w))
        if j is not None: r.append(j); c.append(i)
    return sp.csr_matrix((np.ones(len(r)), (r, c)), shape=(N, N)), len(r)
T9 = np.eye(10, dtype=np.int64)
for i in HUB: T9 = refl_mat(C10, i) @ T9
S10 = refl_mat(C10, 9)
TICKS = {'t1 s10.day9': S10 @ np.linalg.matrix_power(T9, 30), 't2 T10': S10 @ T9}
# source
lab = [xLf(v) for v in V]
S3 = set(tuple(v) for v in SOURCES['S3'])
sig = np.array([1.0 if tuple(r) in S3 else 0.0 for r in R]); sig = sig - sig.mean(); SIG = {tuple(r): s for r, s in zip(R, sig)}
s1 = np.zeros(N, complex); s2 = np.zeros(N, complex)
for i, (x, L, f) in enumerate(lab):
    if L == 0: s1[i] += SIG[x]*Z**f; s2[i] += SIG[x]*Z**f
    if f == 0 and L != 0: s2[i] += SIG[x]*Z**L
HI = [key[tuple(vec(h, 0, 0))] for h in UPR] + [key[tuple(vec(h, 0, 0))] for h in DNR]
RES = []; out = []
def say(s): print(s, flush=True); out.append(s)
say(f"K = {K}: {N} roots, {len(rows)} meeting pairs, degree {deg.min():.0f}..{deg.max():.0f}")
for tn, M in TICKS.items():
    P, kept = tick_perm(M); say(f"  tick {tn}: {kept} of {N} roots stay in the box")
    for rule in ('ii-a', 'ii-b'):
        L_ = (A @ P) if rule == 'ii-a' else (P @ A)
        Mx = (sp.identity(N, format='csr') - L_)
        if N < 10000: lu = spl.splu(Mx.tocsc())
        for sn, s in (('s1', s1), ('s2', s2)):
            if N < 10000: c = lu.solve(s.real) + 1j*lu.solve(s.imag)
            else:
                c = s.copy()
                for it in range(2000):
                    cn = L_ @ c + s
                    if np.linalg.norm(cn - c) < 1e-13*np.linalg.norm(cn): c = cn; break
                    c = cn
                say(f"    fixed-point iterations: {it + 1}")
            resid = np.linalg.norm(Mx @ c - s)/np.linalg.norm(s)
            a = c[HI]
            say(f"  {tn} {rule} {sn}: residual {resid:.1e}; counts up {np.round(a[:3], 5).tolist()} down {np.round(a[3:], 5).tolist()}")
            for rd, g in (('complex', lambda z: z), ('modulus', np.abs), ('real', np.real)):
                o = evaluate(f"C1 K={K} {tn} {rule} {sn} {rd}", g(a[:3]).astype(complex), g(a[3:]).astype(complex))
                o['cat'] = 'C1'; o['K'] = K; o['raw'] = [[z.real, z.imag] for z in a]; RES.append(o); say(report(o))
json.dump(RES, open(f'box_K{K}.json', 'w'), indent=0, default=float)
open(f'box_output_K{K}.txt', 'w').write("\n".join(out) + "\n")
print(f"time {time.time() - t0:.0f} s")
