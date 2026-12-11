"""Run 1885: the lattice of readings behind S_k = 2^16 at k = 20. See lab_notes.md.
Usage: .venv/bin/python sims/run1885/run.py   (exact integer arithmetic; sympy for Smith form / LLL / determinants; numpy only for counting 8x8 minors, checked exactly where it matters)
Nothing imported from another run."""
import sys, json, math, itertools, collections
sys.dont_write_bytecode = True
import numpy as np, sympy as sp
from sympy import Matrix, ZZ, factorint
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.matrices import DomainMatrix
D = "<local-path>"
OUTF = open(D + "out.txt", "w")
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUTF.write(s + "\n"); OUTF.flush()
RES = {}
def fac(n):
    n = abs(int(n))
    if n == 0: return "0"
    f = factorint(n)
    return " ".join(f"{p}^{e}" if e > 1 else f"{p}" for p, e in sorted(f.items())) or "1"
def v2(n):
    n = abs(int(n)); 
    if n == 0: return None
    c = 0
    while n % 2 == 0: n //= 2; c += 1
    return c

# ---------------------------------------------------------------- E8 set-up (integer numpy, python ints via object where needed)
def edges(n): return [(1, 3), (3, 4), (4, 2), (4, 5)] + [(i, i + 1) for i in range(5, n)]
def cartan(n):
    C = np.eye(n, dtype=np.int64) * 2
    for a, b in edges(n): C[a - 1, b - 1] = C[b - 1, a - 1] = -1
    return C
C8 = cartan(8)
def refl(i):
    M = np.eye(8, dtype=np.int64); M[i - 1, :] -= C8[i - 1, :]; return M
def word(order):
    M = np.eye(8, dtype=np.int64)
    for k in order: M = refl(k) @ M
    return M
THETA = np.array([2, 3, 4, 6, 5, 4, 3, 2], dtype=np.int64)
assert THETA @ C8 @ THETA == 2
OUT8 = [4, 2, 3, 5, 1, 6, 7, 8]
c8 = word(OUT8)
sth = np.eye(8, dtype=np.int64) - np.outer(THETA, THETA @ C8)
W = sth @ c8
H0 = word([2, 3, 5, 1, 6, 7, 8])
def order_of(M, cap=200):
    P = M.copy(); I = np.eye(8, dtype=np.int64)
    for k in range(1, cap + 1):
        if (P == I).all(): return k
        P = M @ P
def ring(M, v, K):
    o = [v.copy()]
    for _ in range(K - 1): o.append(M @ o[-1])
    return np.array(o).T          # 8 x K, columns r_j
assert order_of(W) == 30 and order_of(c8) == 30
HO = order_of(H0)
def det_int(A):
    return int(Matrix(A.tolist()).det(method='bareiss'))
def snf_diag(A):
    M = Matrix(A.tolist())
    S = smith_normal_form(M, domain=ZZ)
    d = [abs(int(S[i, i])) for i in range(min(S.shape)) if S[i, i] != 0]
    return sorted(d)
def group_of(d):
    """invariant factors (>1) -> primary decomposition string"""
    parts = collections.Counter()
    for x in d:
        for p, e in factorint(x).items(): parts[(p, e)] += 1
    if not parts: return "trivial"
    return " x ".join(f"(Z/{p**e})^{m}" if m > 1 else f"Z/{p**e}" for (p, e), m in sorted(parts.items()))
def readings(M, rows=None):
    R = C8 @ M
    return R if rows is None else R[[r - 1 for r in rows], :]

KMAX = 60
MW = ring(W, THETA, 120)            # ring of the tick, periodic mod 30
MC = ring(c8, THETA, 120)
MH = ring(H0, THETA, 120)

# ================================================================ PART 1
say("=== PART 1: S_k as the Gram determinant of the lattice of readings Lambda_k = {(<x,r_j>)_{j<k}} in Z^k")
R_all = readings(MW)                 # 8 x 120, R[i,j] = <alpha_i, r_j>
S = {}; SNF_R = {}; SNF_G = {}
bad = 0
for k in range(8, KMAX + 1):
    Rk = R_all[:, :k]
    Gram = Rk @ Rk.T                 # = C G C
    Gk = MW[:, :k] @ MW[:, :k].T
    s1 = det_int(Gram); s2 = det_int(C8 @ Gk)
    if s1 != s2: bad += 1
    S[k] = s1
    SNF_R[k] = snf_diag(Rk); SNF_G[k] = snf_diag(Gram)
say("(a) det(R R^T) = det(C G_k) for k = 8..60: mismatches:", bad, "  (det C = 1, so det(C G C) = det(C G))")
# sum of squared 8x8 minors, k = 20 and small k, and gcd of minors = product of elementary divisors
def minors_stats(k):
    Rk = R_all[:, :k].astype(np.float64)
    cnt = collections.Counter(); tot = 0; g = 0
    combos = itertools.combinations(range(k), 8)
    while True:
        chunk = list(itertools.islice(combos, 20000))
        if not chunk: break
        idx = np.array(chunk)
        sub = Rk[:, idx].transpose(1, 0, 2)     # (n,8,8): rows alpha_i, cols chosen j
        dets = np.rint(np.linalg.det(sub)).astype(np.int64)
        for v, c in zip(*np.unique(dets, return_counts=True)): cnt[int(v)] += int(c)
    tot = sum(v * v * c for v, c in cnt.items())
    g = 0
    for v in cnt:
        g = math.gcd(g, abs(v))
    return cnt, tot, g
say("    Cauchy-Binet check (sum of squared 8x8 minors = S_k; gcd of minors = product of elementary divisors d_i):")
for k in (8, 9, 10, 12, 14, 16, 20):
    cnt, tot, g = minors_stats(k)
    pd = int(np.prod([float(x) for x in SNF_R[k]])) if len(SNF_R[k]) == 8 else 0
    say(f"    k={k}: sum minors^2 = {tot} vs S_k = {S[k]}: {'ok' if tot == S[k] else 'MISMATCH'}; gcd(minors) = {g}, prod d_i = {pd}; values {dict(sorted(cnt.items()))}")
    if k == 20: RES['minors_20'] = {str(a): b for a, b in sorted(cnt.items())}

say("(b) table k: S_k | elementary divisors d_i of R (8 x k) | prod d_i | discriminant group of Lambda_k = coker(C G_k C)")
rows = []
for k in range(8, KMAX + 1):
    dR = SNF_R[k]; dG = SNF_G[k]
    pdR = int(np.prod([float(x) for x in dR])) if dR else 0
    pdR = math.prod(dR)
    disc = [x for x in dG if x != 1]
    say(f"  k={k:2d} S={fac(S[k]) if S[k] else 0:28s} d={dR if len(dR) == 8 and any(x != 1 for x in dR) else 'all 1' if len(dR) == 8 else dR}  disc: {group_of(dG)}  (|disc|={S[k]})")
    rows.append(dict(k=k, S=S[k], d=dR, disc=[int(x) for x in dG]))
RES['table_b'] = rows

# LLL, minimum, kissing, theta
def lll_basis(B):
    """rows of B (integer) -> LLL reduced rows"""
    dm = DomainMatrix.from_Matrix(Matrix(B.tolist())).convert_to(ZZ)
    return np.array(dm.lll().to_Matrix().tolist(), dtype=object).astype(np.int64)
def short_vectors(Gm, bound):
    """all x in Z^n with x^T Gm x <= bound (Fincke-Pohst, floats with slack, exact check); returns list of (norm, x)"""
    n = Gm.shape[0]
    Gf = np.array(Gm, dtype=float)
    Q = np.zeros((n, n)); A = Gf.copy()
    for i in range(n):
        Q[i, i] = A[i, i]
        for j in range(i + 1, n): Q[i, j] = A[i, j] / A[i, i]
        for j in range(i + 1, n):
            for l in range(j, n): A[j, l] -= Q[i, j] * Q[i, l] * Q[i, i]; A[l, j] = A[j, l]
    out = []; x = [0] * n
    Gi = np.array(Gm, dtype=np.int64)
    def rec(i, rem):
        if i < 0:
            xv = np.array(x, dtype=np.int64); nm = int(xv @ Gi @ xv)
            if nm <= bound: out.append((nm, xv.copy()))
            return
        c = sum(Q[i, j] * x[j] for j in range(i + 1, n))
        r = math.sqrt(max(rem, 0) / Q[i, i]) + 1e-9
        lo, hi = math.ceil(-r - c - 1e-9), math.floor(r - c + 1e-9)
        for xi in range(lo, hi + 1):
            x[i] = xi
            t = Q[i, i] * (xi + c) ** 2
            if t <= rem + 1e-7: rec(i - 1, rem - t)
        x[i] = 0
    rec(n - 1, bound + 1e-7)
    return out
def theta_series(Gm, bound):
    sv = short_vectors(Gm, bound)
    c = collections.Counter(nm for nm, _ in sv if nm > 0)
    return dict(sorted(c.items())), sv
def reduce_gram(Gm_basis_rows):
    """given lattice basis rows (in Z^k), return reduced Gram"""
    Bl = lll_basis(Gm_basis_rows)
    return Bl, Bl @ Bl.T
def describe(label, Rk, bound=12, quiet=False):
    Bl, Gr = reduce_gram(Rk)
    g = 0
    for v in Gr.flatten(): g = math.gcd(g, abs(int(v)))
    th, sv = theta_series(Gr, bound)
    even = all(Gr[i, i] % 2 == 0 for i in range(8))
    say(f"  {label}: det = {fac(det_int(Gr))}; LLL Gram diag {[int(Gr[i,i]) for i in range(8)]}; gcd of Gram entries {g}; {'even' if even else 'odd'} lattice")
    say(f"     theta (norm: count, to {bound}): {th}")
    return Bl, Gr, th, sv, g

say("(c) Lambda_20 identified")
R20 = R_all[:, :20]
Bl20, Gr20, th20, sv20, g20 = describe("Lambda_20", R20, bound=16)
say("     Gram (LLL):"); 
for row in Gr20.tolist(): say("      ", row)
RES['lam20'] = dict(gram=Gr20.tolist(), theta=th20, gcd=g20, min=min(th20) if th20 else None)
# candidates with the same determinant 2^16
def is_isometric(G1, G2, maxcount=4000000):
    """G1, G2 integer Gram matrices of equal determinant; backtracking search for a basis of L2 with Gram G1"""
    n = G1.shape[0]
    bound = int(max(G1[i, i] for i in range(n)))
    sv = short_vectors(G2, bound)
    byn = collections.defaultdict(list)
    for nm, x in sv: byn[nm].append(x)
    Gi2 = np.array(G2, dtype=np.int64)
    chosen = []
    cnt = [0]
    def rec(i):
        if i == n: return True
        for x in byn.get(int(G1[i, i]), []):
            ok = True
            for j in range(i):
                if int(chosen[j] @ Gi2 @ x) != int(G1[j, i]): ok = False; break
            if ok:
                chosen.append(x)
                if rec(i + 1): return True
                chosen.pop()
            cnt[0] += 1
            if cnt[0] > maxcount: raise RuntimeError("limit")
        return False
    return rec(0)
E8G = C8.copy()
cands = {"E8(4) = 4C": 4 * C8, "E8(2)+? skip": None, "A1^8 scaled 2 = 4 I": 4 * np.eye(8, dtype=np.int64)}
for nm, G in cands.items():
    if G is None: continue
    dd = det_int(G)
    th_c, _ = theta_series(G, 16)
    same_th = (th_c == th20)
    iso = None
    if dd == S[20]:
        try: iso = is_isometric(Gr20, G)
        except RuntimeError: iso = "search limit"
    say(f"  candidate {nm}: det {fac(dd)}; theta equal to Lambda_20's: {same_th}; isometric: {iso}")
    RES['cand_' + nm] = dict(det=dd, same_theta=same_th, iso=iso)
# dual lattice
Gdual = sp.Matrix(Gr20.tolist()).inv()
den = 1
for v in Gdual: den = math.lcm(den, sp.Rational(v).q)
say("  dual Gram has denominators lcm", den, "; exponent of discriminant group =", den)
RES['exponent20'] = int(den)
# does Lambda_20 have a scaled sublattice relation: Lambda = sqrt2 * L' for an integral L'? gcd of Gram entries already tested (g)

say("(d) windows: other k, and the Coxeter ring")
for k in (10, 12, 15, 18, 24, 30, 11, 28):
    say(f"  tick ring k = {k}: S = {fac(S[k]) if k in S else '-'}; disc {group_of(SNF_G[k])}")
    Bl, Gr, th, sv, g = describe(f"Lambda_{k} (tick)", R_all[:, :k], bound=8)
    RES[f'lam_tick_{k}'] = dict(S=S[k], disc=[int(x) for x in SNF_G[k]], theta=th, gcd=g)
RC = readings(MC)
for k in (11, 20, 28):
    Gc = RC[:, :k] @ RC[:, :k].T
    Vk = det_int(Gc); dg = snf_diag(Gc)
    say(f"  Coxeter ring k = {k}: V = {Vk} = {fac(Vk)}; disc {group_of(dg)}; invariant factors {[x for x in dg if x != 1]}; elem. divisors of readings {snf_diag(RC[:, :k])}")
    Bl, Gr, th, sv, g = describe(f"Lambda_{k} (Coxeter)", RC[:, :k], bound=8)
    RES[f'lam_cox_{k}'] = dict(V=Vk, disc=[int(x) for x in dg], theta=th)


# ---- (e) what the structure is: the clocks. L5 = ker(W^5 - 1) (rank 5), L3 = ker((W+1)(W^2+W+1)) (rank 3), orthogonal for C, index 6 in E8
def int_kernel_rows(A):
    """Z-basis of {y in Z^n : A y = 0}: reduce A^T by unimodular row operations tracking U"""
    A = [[int(x) for x in row] for row in A]; m = len(A); n = len(A[0])
    H = [[A[i][j] for i in range(m)] for j in range(n)]
    U = [[int(i == j) for j in range(n)] for i in range(n)]
    r = 0
    for c in range(m):
        while True:
            nz = [i for i in range(r, n) if H[i][c] != 0]
            if not nz: break
            p = min(nz, key=lambda i: abs(H[i][c]))
            H[r], H[p] = H[p], H[r]; U[r], U[p] = U[p], U[r]
            done = True
            for i in range(r + 1, n):
                if H[i][c] != 0:
                    q = H[i][c] // H[r][c]
                    H[i] = [a - q * b for a, b in zip(H[i], H[r])]; U[i] = [a - q * b for a, b in zip(U[i], U[r])]
                    if H[i][c] != 0: done = False
            if done: r += 1; break
        if r == n: break
    return np.array([U[i] for i in range(n) if all(x == 0 for x in H[i])], dtype=np.int64)
def row_basis(Mx):
    """Z-basis of the row lattice of an integer matrix (Euclidean echelon)"""
    M = [list(map(int, r)) for r in Mx]; n = len(M); m = len(M[0]); r = 0
    for c in range(m):
        while True:
            nz = [i for i in range(r, n) if M[i][c] != 0]
            if not nz: break
            p = min(nz, key=lambda i: abs(M[i][c])); M[r], M[p] = M[p], M[r]
            done = True
            for i in range(r + 1, n):
                if M[i][c]:
                    q = M[i][c] // M[r][c]; M[i] = [a - q * b for a, b in zip(M[i], M[r])]
                    if M[i][c]: done = False
            if done: r += 1; break
        if r == n: break
    return np.array([x for x in M if any(x)], dtype=np.int64)
say("(e) the clocks inside the lattice of readings")
Wm = Matrix(W.tolist()); I8 = sp.eye(8)
def kb(A):
    ns = A.nullspace(); Bm = Matrix.hstack(*ns).T; Bm = Bm * sp.ilcm(*[x.q for x in Bm]); return np.array(Bm.tolist(), dtype=np.int64)
B5 = kb(Wm ** 5 - I8); B3 = kb((Wm + I8) * (Wm ** 2 + Wm + I8))
say("  L5 = ker(W^5-1): rank", B5.shape[0], "elementary divisors of its basis", snf_diag(B5), "(1 = saturated); L3 = ker((W+1)(W^2+W+1)): rank", B3.shape[0], snf_diag(B3))
idx = abs(det_int(np.vstack([B5, B3])))
say("  index [E8 : L5 + L3] =", idx, "; L5 orthogonal to L3 under C:", bool((B5 @ C8 @ B3.T == 0).all()))
def gm(Bx, By, k): return (Bx @ R_all[:, :k]) @ (By @ R_all[:, :k]).T
d5 = {m: det_int(gm(B5, B5, 5 * m)) for m in range(1, 13)}
d3 = {m: det_int(gm(B3, B3, 6 * m)) for m in range(1, 11)}
say("  det of the readings of L5 over k = 5m ticks:", d5, " ; = m^5 for all m:", all(d5[m] == m ** 5 for m in d5))
say("  det of the readings of L3 over k = 6m ticks:", d3, " ; = 72 m^3 for all m:", all(d3[m] == 72 * m ** 3 for m in d3))
cz = {k: bool((gm(B5, B3, k) == 0).all()) for k in range(8, 61)}
say("  cross Gram between L5 and L3 vanishes at k =", [k for k in cz if cz[k]])
RES['clocks'] = dict(index=idx, d5=d5, d3=d3, cross_zero=[k for k in cz if cz[k]])
for k in (30, 60):
    f = det_int(np.block([[gm(B5, B5, k), gm(B5, B3, k)], [gm(B3, B5, k), gm(B3, B3, k)]]))
    say(f"  k={k}: det(readings of L5+L3) = {fac(f)}; S_k x index^2 = {fac(S[k] * idx ** 2)}; equal {f == S[k] * idx ** 2}; = (k/5)^5 x 72 (k/6)^3 = {(k//5) ** 5 * 72 * (k//6) ** 3}")
say("  k = 20: the five clock is complete four times, the clock of three is not complete (20 = 3 x 6 + 2):")
mins = [x @ Bl20 for nm, x in sv20 if nm == 4]
sup = sorted(set(tuple(j for j in range(20) if v[j] != 0) for v in mins))
say("   norm-4 vectors of Lambda_20:", len(mins), "; their supports:", sup)
say("   they are +-(indicator of the ticks j = a mod 5): mutually orthogonal, Gram 4 I_5:", all(set(abs(v[j]) for j in range(20) if v[j]) == {1} for v in mins) and len(sup) == 5)
Mind = np.array([[1 if j % 5 == a else 0 for j in range(20)] for a in range(5)], dtype=np.int64)
inL = []
Bl20q = sp.Matrix(Bl20.tolist())
for a in range(5):
    sol = Bl20q.T.gauss_jordan_solve(sp.Matrix(Mind[a].tolist()))[0]
    inL.append(all(x.is_integer for x in sol))
say("   each indicator is a reading of some x in E8 (integer solution):", inL)
cs = np.array([[sum(Bl20[i, j] for j in range(20) if j % 5 == a) for a in range(5)] for i in range(8)])
Kk = int_kernel_rows(np.array([[sum(Bl20[i, j] for j in range(20) if j % 5 == a) for i in range(8)] for a in range(5)]))
Np = Kk @ Bl20; GNp = Np @ Np.T
Bn, GNpr = reduce_gram(Np)
say(f"   N = span of the five indicators: det 4^5 = {4**5}; N-perp in Lambda_20: rank {Np.shape[0]}, Gram (LLL) {GNpr.tolist()}, det {fac(det_int(GNpr))}; index of N + N-perp in Lambda_20: {int(round(math.sqrt(4**5 * det_int(GNpr) / S[20])))}")
Yp = np.zeros((8, 20), dtype=np.int64)
for i in range(8):
    for j in range(20): Yp[i, j] = 4 * Bl20[i, j] - cs[i, j % 5]
RB = row_basis(Yp); Bp, Gp = reduce_gram(RB)
from fractions import Fraction
Gpq = [[str(Fraction(int(x), 16)) for x in r] for r in Gp.tolist()]
thp, _ = theta_series(Gp, 16 * 6)
say("   projection of Lambda_20 off N (the rest, rank", RB.shape[0], "): Gram =", Gpq, "; det =", Fraction(det_int(Gp), 16 ** 3), "; theta", {str(Fraction(k_, 16)): v for k_, v in thp.items()})
say("   so S_20 = det(N) x det(projection) = 4^5 x 64 = 2^10 x 2^6; the 2^10 is the five clock complete four times; the 2^6 is the determinant of an irregular rank-3 lattice (Gram entries 4, 17/4, 5, -2, 1/2): no scaled root lattice")
RES['lam20_structure'] = dict(N_supports=sup, N_gram="4 I_5", rest_gram=Gpq, rest_det=str(Fraction(det_int(Gp), 16 ** 3)))

# ================================================================ PART 2
say("\n=== PART 2: a doubling per storey?")
def storey_table(label, Mring, chains, ks):
    R = readings(Mring)
    out = {}
    say(f" {label}")
    for cname, chain in chains.items():
        say(f"  chain {cname}")
        for k in ks:
            vals = []
            for n in range(1, 9):
                rows_ = chain[:n]
                Rn = R[[r - 1 for r in rows_], :k]
                s = det_int(Rn @ Rn.T)
                Cn = C8[np.ix_([r - 1 for r in rows_], [r - 1 for r in rows_])]
                cd = det_int(Cn)
                vals.append((s, cd))
            out[(cname, k)] = vals
            say(f"   k={k}: " + "; ".join(f"n={n+1}: {fac(s) if s else 0} [/det C_n={cd}]" for n, (s, cd) in enumerate(vals)))
    return out
first = list(range(1, 9)); last = list(range(8, 0, -1))
chains = {"first n nodes (E_n)": first, "last n nodes (arm from the far end)": last}
T_W = storey_table("tick ring W^j theta: S_k^(n) = det of the Gram of the readings of the sublattice spanned by the chain's first n nodes (divide by det C_n for the coweight version)", MW, chains, (20, 30))
RES['storey_W'] = {f"{a}|{k}": [[int(s), int(c)] for s, c in v] for (a, k), v in T_W.items()}
say("  v_2 and odd part of S_k^(n), first-n chain, k = 8..60: n -> list of k with S pure power of two (S != 0)")
Rfull = readings(MW)
pure = {}
S_n = {}
for n in range(1, 9):
    Rn_all = Rfull[:n, :]
    for k in range(8, KMAX + 1):
        s = det_int(Rn_all[:, :k] @ Rn_all[:, :k].T)
        S_n[(n, k)] = s
    pure[n] = [k for k in range(8, KMAX + 1) if S_n[(n, k)] > 0 and (S_n[(n, k)] & (S_n[(n, k)] - 1)) == 0]
    say(f"   n={n}: k with S_k^(n) a power of two: {pure[n]}; values at those: {[S_n[(n,k)] for k in pure[n]][:6]}")
RES['pure_power_by_storey'] = {str(n): v for n, v in pure.items()}
say("  ratios S_20^(n)/S_20^(n-1) (first-n chain):", [str(sp.Rational(S_n[(n, 20)], S_n[(n - 1, 20)])) if S_n[(n - 1, 20)] else None for n in range(2, 9)])
say("  rank of the hub-less ring H0^j theta (30 vectors):", np.linalg.matrix_rank(MH[:, :30].astype(float)), "(0 counts: theta is fixed by H0?)", bool((H0 @ THETA == THETA).all()))
H = storey_table(f"hub-less turn ring H0^j theta (order {HO})", MH, {"first n nodes (E_n)": first}, (20, 30)) if HO else None
Hn = storey_table("tick ring, start the hub alpha_4 (ring of W^j alpha_4)", ring(W, np.eye(8, dtype=np.int64)[:, 3], 60), {"first n nodes (E_n)": first}, (20, 30))
Cx = storey_table("Coxeter ring c^j theta", MC, {"first n nodes (E_n)": first}, (11, 20, 28))
# (c) v_2 over k up to 120
say("  (c) v_2(S_k) and odd part, k = 8..120 (full E8, tick ring)")
Rf = readings(MW)
v2row = []
for k in range(8, 121):
    s = det_int(Rf[:, :k] @ Rf[:, :k].T)
    v = v2(s); odd = s >> v if s else 0
    v2row.append((k, v, odd))
for k, v, odd in v2row:
    flag = "  <- odd part <= 100" if 0 < odd <= 100 else ""
    if flag or k % 10 == 0 or k == 20:
        say(f"   k={k:3d} v2={v:2d} odd part {fac(odd)}{flag}")
RES['v2_table'] = [(k, v, int(o)) for k, v, o in v2row]
big = sorted(v2row, key=lambda t: -t[1])[:10]
say("   largest v_2:", [(k, v) for k, v, o in big])
say("   v_2 by residue class mod 30 (k = 8..120): ", {r: sorted(set(v for k, v, o in v2row if k % 30 == r)) for r in range(30)})
# (d) tables
say("  (d) roots, slabs, Weyl orders by storey (first-n chain) -- counted from the 240 roots; |W| textbook")
# all roots
roots = set(); fr = [tuple(np.eye(8, dtype=np.int64)[i]) for i in range(8)]; roots.update(fr)
while fr:
    new = []
    for r in fr:
        for i in range(1, 9):
            t = tuple(refl(i) @ np.array(r))
            if t not in roots: roots.add(t); new.append(t)
    fr = new
ROOTS = np.array(sorted(roots)); assert len(ROOTS) == 240
WEYL = {1: 2, 2: 4, 3: 12, 4: 120, 5: 1920, 6: 51840, 7: 2903040, 8: 696729600}
prev = 0; prevW = 1; tab = []
for n in range(1, 9):
    sup = np.array([all(r[j] == 0 for j in range(n, 8)) for r in ROOTS])
    cnt = int(sup.sum()); slab = cnt - prev
    # slab: roots whose last support node is n; coefficient of alpha_n in {+-1, +-2,..}
    last = ROOTS[sup & np.array([r[n - 1] != 0 for r in ROOTS])]
    cf = collections.Counter(abs(int(r[n - 1])) for r in last)
    tab.append(dict(n=n, roots=cnt, slab=slab, coeff=dict(cf), weyl=WEYL[n], root_ratio=cnt / prev if prev else None, weyl_ratio=WEYL[n] // prevW))
    say(f"   n={n}: roots {cnt}, slab {slab} (alpha_n coefficient counts {dict(cf)}); ratio roots {cnt/prev if prev else '-'}; |W| {WEYL[n]}, |W_n|/|W_(n-1)| = {WEYL[n]//prevW}; half-slab {slab//2}")
    prev = cnt; prevW = WEYL[n]
RES['storeys'] = tab

# ================================================================ PART 3
say("\n=== PART 3: sixteen")
J = np.ones((8, 8), dtype=np.int64)
L8 = np.eye(8, dtype=np.int64) - J
C16 = np.zeros((16, 16), dtype=np.int64); C16[:8, :8] = C8; C16[8:, 8:] = L8
say("  E16 = E8 + eight null links, Gram diag(C, 1 - J): det", det_int(C16))
def e16_vectors(k, mode):
    cols = []
    for j in range(k):
        r = MW[:, j + 1]; c = int(r @ C8 @ THETA)          # tick T_i on r_j: r_(j+1) + <r_(j+1), theta> n_i
        for i in (range(8) if mode == "all" else [j % 8]):
            v = np.zeros(16, dtype=np.int64); v[:8] = r; v[8 + i] = c; cols.append(v)
    return np.array(cols).T
e16 = {}
for mode in ("all", "cyclic"):
    say(f"  mode {mode}: lattice of readings of E16 along k ticks: rows of R = C16 V (16 x N); rank, Gram determinant of its Z-basis (E16 is not unimodular: det -7), and the pseudo-determinant of C16 G")
    for k in range(8, KMAX + 1):
        V = e16_vectors(k, mode); R16 = C16 @ V
        rb = row_basis(R16); rk = rb.shape[0]
        d = det_int(rb @ rb.T) if rk else 0
        e16[(mode, k)] = (rk, d)
    for k in (16, 20, 24, 30):
        rk, d = e16[(mode, k)]
        say(f"    k={k}: rank {rk}, Gram det of the readings lattice {d} = {fac(d) if d else 0}; v2 = {v2(d)}")
    po = [k for k in range(8, KMAX + 1) if e16[(mode, k)][1] != 0 and e16[(mode, k)][1] & (e16[(mode, k)][1] - 1) == 0]
    say(f"    pure powers of two among k = 8..60: {po}; ranks: {sorted(set(r for r, _ in (e16[(mode, k)] for k in range(8, KMAX + 1))))}")
    RES[f'e16_{mode}'] = {k: [int(e16[(mode, k)][0]), int(e16[(mode, k)][1])] for k in range(8, KMAX + 1)}
say("  (the vectors r + <r,theta> n_i obey one linear relation for every i together, so the rank is 15, not 16: a null direction of the form)")
# (b) D8 frame
say("  (b) D8 frame: D8 = extended diagram minus node 1: simple roots a0 = -theta, a8, a7, a6, a5, a4 (chain e1-e2 ... e6-e7), a3 = e7-e8, a2 = e7+e8")
def d8_coords(vec):
    x = np.array(vec, dtype=np.int64)
    p = lambda i: int(x @ C8[:, i - 1])        # <x, alpha_i>
    p0 = -int(x @ C8 @ THETA)
    u = [None] * 9
    u7 = sp.Rational(p(3) + p(2), 2); u8 = sp.Rational(p(2) - p(3), 2)
    u[7], u[8] = u7, u8
    u[6] = u[7] + p(4); u[5] = u[6] + p(5); u[4] = u[5] + p(6); u[3] = u[4] + p(7); u[2] = u[3] + p(8); u[1] = u[2] + p0
    return [u[i] for i in range(1, 9)]
# check: all 240 roots land on the 112 + 128 pattern
t_vec = 0; t_spin = 0; badr = 0
for r in ROOTS:
    u = d8_coords(r)
    nm = sum(a * a for a in u)
    if nm != 2: badr += 1
    if all(a.q == 1 for a in u): t_vec += 1
    elif all(a.q == 2 for a in u): t_spin += 1
    else: badr += 1
say(f"    240 roots in the frame: vector type (integer, +-e_i +- e_j) {t_vec}, spinor type (all +-1/2) {t_spin}, bad {badr}")
RES['d8_frame'] = dict(vector=t_vec, spinor=t_spin, bad=badr)
for K in (20, 30):
    say(f"    ring vectors r_0..r_{K-1} in the frame:")
    types = []
    for j in range(K):
        u = d8_coords(MW[:, j])
        if all(a.q == 2 for a in u):
            types.append("S:" + "".join("+" if a > 0 else "-" for a in u))
        else:
            types.append("V:" + ",".join(f"{'+' if a > 0 else '-'}e{i+1}" for i, a in enumerate(u) if a != 0))
    ns = sum(t.startswith("S") for t in types)
    say(f"     {ns} spinor type, {K - ns} vector type")
    say("     " + " | ".join(f"{j}:{t}" for j, t in enumerate(types)))
    RES[f'ring_types_{K}'] = dict(spinor=ns, vector=K - ns, list=types)
# mod 2 code of readings
say("  (c) mod-2 code of the readings: row space of R_k mod 2 in F_2^k")
def rank_f2(A):
    A = (A % 2).astype(np.uint8).copy(); r = 0
    for c in range(A.shape[1]):
        piv = [i for i in range(r, A.shape[0]) if A[i, c]]
        if not piv: continue
        A[[r, piv[0]]] = A[[piv[0], r]]
        for i in range(A.shape[0]):
            if i != r and A[i, c]: A[i] ^= A[r]
        r += 1
        if r == A.shape[0]: break
    return r
dims = {k: rank_f2(R_all[:, :k]) for k in range(8, KMAX + 1)}
say("   dimension of R_k mod 2 for k = 8..60:", dims)
RES['code_dims'] = dims
first_full = min(k for k, d in dims.items() if d == 8)
say("   first k with dimension 8:", first_full, "; all k >= that have 8:", all(d == 8 for k, d in dims.items() if k >= first_full))
def code_words(k):
    Rm = (R_all[:, :k] % 2).astype(np.uint8)
    words = []
    for bits in itertools.product((0, 1), repeat=8):
        w = np.zeros(k, dtype=np.uint8)
        for b, row in zip(bits, Rm):
            if b: w ^= row
        words.append(w)
    return np.array(words)
for k in (16, 20, 30):
    Wd = code_words(k)
    wt = collections.Counter(int(w.sum()) for w in Wd)
    nwords = len(set(map(bytes, Wd)))
    minw = min(x for x in wt if x > 0)
    # dual code weights by MacWilliams
    n = k; dim = int(np.log2(nwords))
    dual = {}
    for j in range(n + 1):
        tot = 0
        for w, c in wt.items():
            # Krawtchouk K_j(w)
            kk = sum((-1) ** i * math.comb(w, i) * math.comb(n - w, j - i) for i in range(j + 1))
            tot += c * kk
        dual[j] = tot // nwords
    dmin = min(j for j in range(1, n + 1) if dual[j] > 0)
    selforth = all(int(a @ b) % 2 == 0 for a in Wd[:64] for b in Wd[:64])
    even = all(w % 2 == 0 for w in wt)
    de = all(w % 4 == 0 for w in wt)
    say(f"   k={k}: words {nwords} (dim {dim}), weights {dict(sorted(wt.items()))}, min weight {minw}; dual distance {dmin}; all even {even}; doubly even {de}; self-orthogonal(sample) {selforth}")
    RES[f'code_{k}'] = dict(dim=dim, weights=dict(sorted(wt.items())), minw=minw, dual_dist=dmin)
json.dump(RES, open(D + "results.json", "w"), default=lambda o: int(o) if hasattr(o, '__int__') else str(o), indent=1)
say("done")
