import sys, time, importlib.util, json, math
spec = importlib.util.spec_from_file_location("lib05", "<local-path>")
L = importlib.util.module_from_spec(spec); spec.loader.exec_module(L)
sp = L.sp; np = L.np
t0 = time.time()
N = 61
C = L.cartan_N(N); Fm, Gm, T = L.bip(C)
Tm = sp.Matrix(T)
res = {}
pk = {}
for h in (8, 18):
    P = L.pocket(N, h)
    pk[h] = P
    d = P["B"].shape[0]
    print("h", h, "dim", d, "det Gram", P["Gram"].det(), "signature (pos defn check)", all(P["Gram"][:k,:k].det() > 0 for k in range(1, d+1)), round(time.time()-t0,1), flush=True)
    # order of T on pocket: T B^T = B^T A ; find A, then order
    Bm = P["B"]; TB = (Tm * Bm.T)
    A = (Bm * P["C"] * Bm.T).inv() * (Bm * P["C"] * TB)    # coordinates of T v in basis (rows of B) -> d x d  (T-action matrix in basis)
    # T v_i = sum_j A[j,i] v_j
    assert TB == Bm.T * A
    k = 1; Ak = A
    while Ak != sp.eye(d): Ak = Ak * A; k += 1
    half = A**(k//2)
    print("   order of T on pocket", k, "half turn = -1 ?", half == -sp.eye(d), "T^(k/2) eigen / charpoly", sp.factor(A.charpoly().as_expr()))
    res[h] = dict(dim=d, det=str(P["Gram"].det()), order=k, half_is_minus_one=bool(half == -sp.eye(d)))
    pk[h]["A"] = A; pk[h]["k"] = k
# combined
k8, k18 = pk[8]["k"], pk[18]["k"]
print("joint order", math.lcm(k8, k18))
# cross gram
print("cross Gram zero:", (pk[8]["B"] * pk[8]["C"] * pk[18]["B"].T) == sp.zeros(4, 6))
# any common half turn? need k=k8/2 mod k8 and k18/2 mod k18
cand = [k for k in range(math.lcm(k8, k18)) if (k % k8 == k8//2) and (k % k18 == k18//2)]
print("power of T giving -1 on both pockets:", cand)
# S forms
S = {h: L.Smatrix(pk[h]) for h in (8, 18)}
S10 = S[8] + S[18]
def tolist(M): return [[str(M[i, j]) for j in range(8)] for i in range(8)]
json.dump({"S8": tolist(S[8]), "S18": tolist(S[18]), "S10": tolist(S10),
           "info": {str(h): res[h] for h in res}}, open("partD_S.json", "w"))
print("rank S8", S[8].rank(), "rank S18", S[18].rank(), "rank S10", S10.rank())
# time component: coefficient of node 9 in P(r,0)
def node9(h, r):
    Pk = pk[h]; N_ = Pk["N"]
    E = sp.zeros(N_, 8)
    for i in range(8): E[i, i] = 1
    W = Pk["B"] * Pk["C"] * E          # d x 8
    coef = Pk["Ginv"] * W              # coords of projection in basis B: d x 8
    return (Pk["B"].T * coef)           # N x 8 : coefficient vector of P(r,0) on all N nodes
json.dump({str(h): [[str(x) for x in row] for row in node9(h, None).tolist()] for h in (8, 18)}, open("partD_P.json", "w"))
print("done", round(time.time()-t0, 1))
