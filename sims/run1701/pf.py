"""All 256 orientations (cuts) of the E9 part: the Coxeter element T_o, its Phi_12 pocket, the copy weights. Same tail (bipartite) as run 1534."""
import sys, json, itertools, time
sys.path.insert(0,'<local-path>')
from multiprocessing import Pool
import numpy as np
from fractions import Fraction as Fr
sys.path.insert(0, '<local-path>')
from tower import e8, standard_model
from sympy.polys.matrices import DomainMatrix
import sympy as sp
N = 18
def cartan_N(n):
    C = np.zeros((n, n), dtype=np.int64)
    C[:8, :8] = np.array(e8.CARTAN)
    for i in range(n): C[i, i] = 2
    for i in range(7, n-1): C[i, i+1] = C[i+1, i] = -1
    return C
C = cartan_N(N)
EDGES9 = [(1,3),(3,4),(4,2),(4,5),(5,6),(6,7),(7,8),(8,9)]
Fset = {2,3,5,7,9,11,13,15,17}
def mirror(idx):
    M = np.eye(N, dtype=np.int64)
    M[idx, :] -= C[idx, :]
    return M
MIR = [mirror(i) for i in range(N)]
def coxeter(bits):
    # orientation: edge (a,b) from earlier to later; default earlier = the F node
    before = {}
    for e, (a, b) in enumerate(EDGES9):
        f, g = (a, b) if a in Fset else (b, a)
        if bits[e]: f, g = g, f
        before[(f, g)] = True
    for i in range(9, N):   # tail edges (i,i+1) 1-based 10.. : bipartite
        a, b = i, i+1
        f, g = (a, b) if a in Fset else (b, a)
        before[(f, g)] = True
    # topological order by repeated sources
    nodes = set(range(1, N+1)); order = []
    preds = {v: set() for v in nodes}
    for (f, g) in before: preds[g].add(f)
    while nodes:
        srcs = [v for v in sorted(nodes) if not (preds[v] & nodes)]
        assert srcs, 'cycle'
        order.append(srcs[0]); nodes.remove(srcs[0])
    T = np.eye(N, dtype=np.int64)
    for v in order:               # earliest applied first
        T = MIR[v-1] @ T
    return T
SM = standard_model.build()
COPY_OF = SM['COPY']; MEMBER_OF = SM['member']; LAB = standard_model.LAB
ROOTS = e8.ROOTS
mat_idx = {}
for r in ROOTS:
    cp = COPY_OF.get(r)
    if cp in LAB: mat_idx[r] = LAB.index(cp)+1
def job(bits):
    T = coxeter(bits)
    T2 = T@T; A = T2@T2 - T2 + np.eye(N, dtype=np.int64)
    dm = DomainMatrix.from_Matrix(sp.Matrix(A.tolist())).convert_to(sp.QQ)
    ns = dm.nullspace().to_Matrix()          # rows = basis
    dim = ns.shape[0]
    if dim != 4: return dict(bits=bits, dim=dim)
    Bm = sp.Matrix(ns).T                      # 18x4 rational
    Cs = sp.Matrix(C.tolist())
    G = Bm.T*Cs*Bm; Ginv = G.inv()
    # zero nodes: coordinates all zero
    zero_nodes = [i+1 for i in range(N) if all(Bm[i, j] == 0 for j in range(4))]
    per = {1: [], 2: [], 3: [], 4: []}
    for r, ci in mat_idx.items():
        v = sp.Matrix(list(r)+[0]*(N-8))
        p = Bm.T*Cs*v
        per[ci].append((MEMBER_OF(r), (p.T*Ginv*p)[0, 0]))
    means = {ci: sum(x for m, x in per[ci])/16 for ci in per}
    return dict(bits=bits, dim=4, zero_nodes=zero_nodes, det=str(sp.nsimplify(G.det())),
                means={ci: str(means[ci]) for ci in means},
                member_means={ci: {m: str(sum(x for mm, x in per[ci] if mm == m)/sum(1 for mm, x in per[ci] if mm == m)) for m in standard_model.MEMBERS} for ci in per})
if __name__ == '__main__':
    t0 = time.time()
    allbits = list(itertools.product([0, 1], repeat=8))
    if len(sys.argv) > 1 and sys.argv[1] == 'test':
        r = job((0,)*8); print(r, time.time()-t0); sys.exit()
    with Pool(6) as pool:
        res = pool.map(job, allbits, chunksize=4)
    json.dump(res, open('<local-path>', 'w'), indent=0)
    print('done', time.time()-t0)
