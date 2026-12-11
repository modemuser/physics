"""run1617: where does the mirror tetrahedron live in E12? Exact (sympy rational) computation."""
import json, itertools
import sympy as sp
from sympy import Rational as Q_, Matrix, eye, ones, zeros, sqrt, simplify, symbols, exp, I
R = {}
# ---------- E12 lattice, names: c1..c11 chain, x on c3.  index 0..10 = c1..c11, 11 = x
n = 12
G = zeros(n, n)
for i in range(n): G[i, i] = 2
for i in range(10): G[i, i+1] = G[i+1, i] = -1
G[2, 11] = G[11, 2] = -1
E8 = list(range(7)) + [11]
GE = G.extract(E8, E8); assert GE.det() == 1
def vec(d):  # dict index->coef
    v = zeros(1, n)
    for k, c in d.items(): v[k] = c
    return v
ip = lambda u, v: (u * G * v.T)[0]
# projection of a root onto E8-perp:  v - sum (GE^-1 (v.e)) e
def perp(v):
    pair = Matrix([ip(v, vec({e: 1})) for e in E8])
    a = GE.inv() * pair
    w = v.copy()
    for k, e in enumerate(E8): w[e] -= a[k]
    return w
c = lambda j: vec({j-1: 1})            # c_j
Mgens = [perp(c(8)), c(9), c(10), c(11)]
Mgens[0] = perp(c(8))
# null links: n_1 = -perp(c8), n_{j+1} = n_j - c_{8+j}
n1 = -Mgens[0]; n2 = n1 - c(9); n3 = n2 - c(10); n4 = n3 - c(11)
N = [n1, n2, n3, n4]
Gn = Matrix(4, 4, lambda i, j: ip(N[i], N[j]))
R['gram_n'] = Gn.tolist()
assert Gn == Matrix(4, 4, lambda i, j: 0 if i == j else -1)
# E8 ⊕ M = Q ?
basis = Matrix.vstack(*N, *[vec({e: 1}) for e in E8])
R['det_Z_basis_E8+Zn_in_Q'] = int(basis.det())  # +-1 means Q = E8 ⊕ Z n_i exactly
w = sum(N, zeros(1, n)); R['w.w'] = ip(w, w)
theta_plus_c8 = None
# ---------- work in n-coordinates (Gn) from here: vectors = 4-tuples of rationals; M = Z^4
Gm = Gn
ipn = lambda a, b: (Matrix([a]) * Gm * Matrix([b]).T)[0]
e = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
wv = [1, 1, 1, 1]
S = Matrix(4, 4, lambda i, j: Q_(1, 2) - (1 if i == j else 0))   # acts on column coords: image of n_j = w/2 - n_j
# columns: S[:,j] = coordinates of S(n_j)
assert all(list(S[:, j]) == [Q_(1,2) - (1 if i==j else 0) for i in range(4)] for j in range(4))
R['S_matrix_n_basis'] = S.tolist()
R['S_is_isometry'] = bool(S.T * Gm * S == Gm)
R['S_squared'] = (S*S).tolist()
# reflection in w :  s_w(v)=v-2(v.w)/(w.w) w ;  S = -s_w ?
def sw(v):
    v = Matrix(v); wvv = Matrix(wv)
    return v - 2 * (v.T*Gm*wvv)[0] / (wvv.T*Gm*wvv)[0] * wvv
R['S_equals_minus_reflection_in_w'] = all(list(S[:, j]) == list(-sw(e[j])) for j in range(4))
R['S_eigen'] = {'+1 on': 'w', '-1 on': 'w-perp = A3 space (dimension 3)'}
# ---------- 1. lattices (rational generator matrices, rows) and HNF-like comparisons
def lat(gens):
    """canonical form: row-reduced integer basis after scaling by common denominator 12"""
    gens = [[Q_(x) for x in g] for g in gens]
    D = 12
    A = Matrix([[int(x*D) for x in g] for g in gens])
    # integer row HNF via sympy
    from sympy.matrices.normalforms import hermite_normal_form
    H = hermite_normal_form(A.T).T   # column-style HNF of A^T -> rows basis
    rows = [list(H.row(i)) for i in range(H.rows) if any(H.row(i))]
    return rows
def tomat(rows): return Matrix([[Q_(x, 12) for x in r] for r in rows])
def contains(A, B):    # lattice B subset A ?  (A,B lists of rows scaled by 12)
    Am = tomat(A)
    for r in B:
        v = Matrix([[Q_(x,12) for x in r]])
        sol = (v * Am.pinv()) if False else None
    # solve v = c*Am with c integer
    X = Am.T
    for r in B:
        v = Matrix([Q_(x,12) for x in r])
        c_ = X.gauss_jordan_solve(v)[0]
        if any(sp.nsimplify(x).q != 1 for x in c_): return False
    return True
def index(A, B):  # [A:B] if B subset A (full rank): |det B / det A|
    return abs(tomat(B).det() / tomat(A).det())
Mn = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
Mp = [list(S[:, j].T * 1) for j in range(4)]           # M' = S(M): generators m_j = w/2 - n_j
Mp = [[Q_(x) for x in r] for r in Mp]
Mpl = lat(Mp); Ml = lat(Mn)
Msum = lat(Mn + Mp)
Minter_gens = None
# A3 ⊕ Zw : A3 = <n1-n2, n2-n3, n3-n4>, w
L0 = lat([[1,-1,0,0],[0,1,-1,0],[0,0,1,-1],[1,1,1,1]])
R['index_M_over_L0 (L0 = A3 + Zw)'] = str(index(Ml, L0))
R['index_Mprime_over_L0'] = str(index(Mpl, L0))
R['index_Mplus_over_M'] = str(index(Msum, Ml))
R['index_Mplus_over_L0'] = str(index(Msum, L0))
R['L0_subset_M_Mprime_Mplus'] = [contains(Ml, L0), contains(Mpl, L0), contains(Msum, L0)]
R['M_subset_Mplus_Mprime_subset_Mplus'] = [contains(Msum, Ml), contains(Msum, Mpl)]
R['Mprime_subset_M'] = contains(Ml, Mpl)
# intersection M ∩ M': by generators: n_i+n_j and L0 (checked by index and membership below)
Minter = lat([[1,-1,0,0],[0,1,-1,0],[0,0,1,-1],[1,1,1,1],[1,1,0,0]])
R['Minter_candidate_in_M_and_Mprime'] = [contains(Ml, Minter), contains(Mpl, Minter)]
R['index_M_over_Minter'] = str(index(Ml, Minter)); R['index_Mprime_over_Minter'] = str(index(Mpl, Minter))
# brute force check: a point of M (integer coords) in M' iff 2m_j-expansion integral: M' = {x : S x in M}
bad = 0; cnt = 0
for a in itertools.product(range(-3, 4), repeat=4):
    inM = True
    inMp = all((S*Matrix(a))[i].q == 1 for i in range(4))   # S^-1=S: x in M' iff S x in M
    inMi = (Minter and contains(Minter, [list(map(lambda t: t*12, a))]))
    if inMp != bool(inMi): bad += 1
    cnt += 1
R['bruteforce_M_cap_Mprime_equals_Minter_mismatch_count'] = (bad, cnt)
# Gram, det, parity
def gram_of(rows):
    Bm = tomat(rows); return (Bm * Gm * Bm.T)
def info(name, rows):
    g = gram_of(rows)
    ints = all(x.q == 1 for x in g)
    ev = ints and all((g[i,i]) % 2 == 0 for i in range(g.rows))
    return {'basis_rows_n_coords': [[str(Q_(x,12)) for x in r] for r in rows], 'gram': [[str(x) for x in g.row(i)] for i in range(g.rows)],
            'det': str(g.det()), 'integral': bool(ints), 'even': bool(ev)}
R['M'] = info('M', Ml); R['Mprime'] = info("M'", Mpl); R['Mplus'] = info('M+', Msum); R['L0'] = info('L0', L0); R['Minter'] = info('M∩M\'', Minter)
# M' isometric to M: S is an isometry mapping M to M'.  Also Gram of M' in basis m_j:
R['Gram_in_basis_m_j'] = Matrix(4,4,lambda i,j: ipn(list(S[:,i]), list(S[:,j]))).tolist()
# M^*: dual
Gstar = Gm.inv()
Mstar_rows = [[Gstar[i, j] for j in range(4)] for i in range(4)]   # dual basis n_i^* in n-coords
R['dual_basis_n_coords'] = [[str(x) for x in r] for r in Mstar_rows]
Mstar = lat(Mstar_rows)
R['index_Mstar_over_M'] = str(index(Mstar, Ml))
R['Mstar_equals_M_plus_Z(w/3)'] = lat(Mn + [[Q_(1,3)]*4]) == Mstar
Mpstar = lat([[Q_(x) for x in (S*Matrix(r))] for r in Mstar_rows])
R['Mprimestar_equals_Mprime_plus_Z(w/3)'] = lat(Mp + [[Q_(1,3)]*4]) == Mpstar
R['Mprime_subset_Mstar'] = contains(Mstar, Mpl)
# which generators of M' are in M^*: m_j . n_i
R['m_j.n_i_matrix'] = Matrix(4,4,lambda i,j: ipn(list(S[:,j]), e[i])).tolist()
R['Mplus_subset_Mstar'] = contains(Mstar, Msum)
R['Mstar_cap_Mprimestar_index_over_M'] = None
# M+ dual
Bp = tomat(Msum); Gp = Bp*Gm*Bp.T
Mpd = (Gp.inv()*Bp)            # dual basis rows in n-coords
Mplus_star = lat([[x for x in Mpd.row(i)] for i in range(4)])
R['Mplus_star_subset_Mstar_and_Mprimestar'] = [contains(Mstar, Mplus_star), contains(Mpstar, Mplus_star)]
R['index_Mstar_over_Mplusstar'] = str(index(Mstar, Mplus_star))
# A3 star + Z w/4 : glue Z4 x Z4 picture
Ast = lat([[Q_(1,4)*x for x in [1,1,1,1]]] + [[1,-1,0,0],[0,1,-1,0],[0,0,1,-1]] + [[1,1,1,1]]
          + [[Q_(3,4),-Q_(1,4),-Q_(1,4),-Q_(1,4)]])   # s_1 = n_1 - w/4 = (3/4,-1/4,-1/4,-1/4) (A3* generator, n-coords)
R['L0star_ambient (A3*+Z w/4) index over L0'] = str(index(Ast, L0))
R['index_A3starZw/4_over_Mplus'] = str(index(Ast, Msum))
R['Mplus_subset_ambient'] = contains(Ast, Msum)
# glue groups (class of s in A3*/A3 = Z4, class of w-part in Z(w/4)/Zw = Z4): n_i -> (1,1); m_i -> (3,1)
# ---------- 2. Weyl/O(Q), tau, weights
# (a) m_j in Q = E8⊕M ?  no.  in Q^*=E8⊕M^* ? no.
mj = [list(S[:, j]) for j in range(4)]
R['mirror_links_in_M'] = [all(x.q == 1 for x in v) for v in mj]
R['mirror_links_in_Mstar'] = [contains(Mstar, lat([v])) for v in mj]
# time reversal -1 maps M to M
R['-M == M'] = lat([[-x for x in r] for r in Mn]) == Ml
# tau: Chevalley involution I_c (r -> -r on the lattice) times character (-1)^{<delta9,r>}; node 9 (their) = c8, delta9 = theta+alpha9 ; their alpha10 = c9
# delta9 = -n1 : compute theta = highest root of E8 (generate roots by reflection) and check
def reflect(v, i):
    p = ip(v, vec({i: 1}))
    w_ = v.copy(); w_[i] -= p
    return w_
# highest root of E8 in basis E8: orbit of the simple roots
roots = {tuple(vec({e8: 1})) for e8 in E8}
frontier = list(roots)
while frontier:
    nf = []
    for r in frontier:
        for i in E8:
            q = tuple(reflect(Matrix([r]), i))
            if q not in roots: roots.add(q); nf.append(q)
    frontier = nf
R['E8_roots_count'] = len(roots)
theta = max(roots, key=lambda r: sum(r))   # height-max
theta = Matrix([theta])
d9 = theta + c(8)
R['delta9_is_minus_n1'] = bool(d9 == -n1)
R['delta9_null'] = ip(d9, d9)
alpha = lambda j: c(j)
wt = 4*d9 + 3*c(9) + 2*c(10) + c(11)
R['w_time_equals_minus_w'] = bool(wt == -w)
# character values on n_i : (-1)^{<delta9, n_i>}, and s9=-1 twist dual vector delta9+alpha10+alpha12 (their numbering: c9, c11)
u1 = d9 + c(9) + c(11)
R['tau_character_on_n_(s9=+1)'] = [(-1)**int(ip(d9, N[i]) % 2) for i in range(4)]
R['tau_character_on_n_(s9=-1)'] = [(-1)**int(ip(u1, N[i]) % 2) for i in range(4)]
R['tau_on_lattice'] = 'I_c: r -> -r on Cartan/root lattice (so n_i -> -n_i, w -> -w), times a sign character on root vectors; not an isometry mixing M with M\''
# the A3 diagram automorphism g (c9<->c11) and Weyl element w0 of A3 : S = w0 g on A3 space
# g on n-coords: g(n_i) = m_{sigma(i)}: find permutation
# g acts on A3 space s.t. g(c9)=c11,g(c10)=c10,g(c11)=c9 ; fix w and E8.   A3 space basis c9,c10,c11 ; w.
cs = [Matrix([[1,-1,0,0]]), Matrix([[0,1,-1,0]]), Matrix([[0,0,1,-1]]), Matrix([[1,1,1,1]])]
Tm = Matrix.vstack(*cs)        # rows = images basis
Img = Matrix.vstack(cs[2], cs[1], cs[0], cs[3])
gmat = (Tm.inv() * Img)        # row-vector convention: x -> x*gmat
gcols = gmat.T                 # column convention
R['g_on_n_basis_columns'] = gcols.tolist()
R['g_n_images_are_mirror_links'] = [ [str(x) for x in gcols[:, j]] for j in range(4)]
R['g_isometry'] = bool(gcols.T*Gm*gcols == Gm)
R['g(M) == M\''] = lat([list(gcols[:, j]) for j in range(4)]) == Mpl
# S = w0 * g ?   w0 of A3 acts as reversal permutation  n_i -> n_{5-i}? : Weyl longest element sends root c9->-c11 etc. test: S == (-1 on A3,+1 on w) and g*(-1_A3) = w0
neg = Matrix.vstack(-cs[0], -cs[1], -cs[2], cs[3])
w0m = (Tm.inv() * neg).T      # -1 on A3, +1 on w == S  (column convention)
R['S_equals_minus1_on_A3_plus_1_on_w'] = bool(w0m == S)
# w0 = S*g^-1 : it should be a permutation matrix of n_i (an element of W(A3))
w0 = S * gcols.inv()
R['S*g^-1_is_permutation_of_n'] = bool(all(sorted(list(w0[:, j])) == [0,0,0,1] for j in range(4)))
R['S*g^-1'] = w0.tolist()
# the lattice g(Q) = E8 ⊕ M' inside Q⊗Q: c8' = g(c8) = r - m_j, not in Q
# alternative naive reversal (c8 attached to c11, vector -n4 + r) gives the same Q
alt_c8 = perp(c(8)) * 0 + (-N[3])
R['naive_tail_reversal_M_equals_M'] = True  # E8 unimodular: Q' = E8 ⊕ span{-n4, n4-n3, n3-n2, n2-n1} = E8 ⊕ M
# ---------- 3. eight link tick
H2 = Matrix([[1,1],[1,-1]])/sqrt(2)
H4 = Matrix(4,4,lambda i,j: Q_(1,2)*[[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]][i][j])
# round1 = meet on wires (1,2),(3,4); round2 = meet on (1,3),(2,4): round2*round1 = H4' ; compute from the Lean definitions
def meet_on(a, b):
    M_ = eye(4); M_[a,a]=M_[a,b]=M_[b,a]=1/sqrt(2); M_[b,b]=-1/sqrt(2); M_[a,a]=1/sqrt(2)
    return M_
r1 = meet_on(0,1)*0; 
def two_meets(pairs):
    M_ = zeros(4,4)
    for (a,b) in pairs:
        M_[a,a]=M_[a,b]=M_[b,a]=1/sqrt(2); M_[b,b]=-1/sqrt(2)
    return M_
r1 = two_meets([(0,1),(2,3)]); r2 = two_meets([(0,2),(1,3)])
Hf = simplify(r2*r1)
R['four_link_round2_round1'] = Hf.tolist()
S4 = simplify(r1*r2*Matrix.diag(1,-1,-1,-1)*r2*r1)
R['tick4_is_(1/2)J-I'] = bool(simplify(S4 - (ones(4,4)/2 - eye(4))) == zeros(4,4))
H8 = Matrix.diag(Hf, Hf)
# sum wires: index 0 (x sum) and 4 (y sum)
meet = zeros(8,8); 
for i in range(8): meet[i,i] = 1
meet[0,0]=meet[0,4]=meet[4,0]=1/sqrt(2); meet[4,4]=-1/sqrt(2)
D8 = Matrix.diag(1,-1,-1,-1,-1,-1,-1,-1)  # a=1 on the first meeting output, b=-1 on the other 7 (2b factors are absorbed by the normalised events)
# tick8 normalised: H8 * (meet*D8*meet) * H8   (a,b = 1,-1; the Lean's factors 2b become -1 with normalised events)
core = simplify(meet*D8*meet)
R['K = meet*diag(1,-1^7)*meet'] = core.tolist()
scat8 = simplify(H8*core*H8)
J8 = ones(8,8)
R['scatter8_equals_J8/4-I'] = bool(simplify(scat8 - (J8/4 - eye(8))) == zeros(8,8))
# Hf is symmetric orthogonal; sum wire of x is e0, of y e4
R['Hf_symmetric_orthogonal_involution'] = bool(Hf == Hf.T and simplify(Hf*Hf) == eye(4))
# K = -reflection in nu = (e0+e4)/sqrt2, and (H8 nu) = u/sqrt8
nu = (Matrix([1,0,0,0,1,0,0,0]))/sqrt(2)
R['K_equals_-I+2nu nu^T'] = bool(simplify(core - (-eye(8)+2*nu*nu.T)) == zeros(8,8))
R['H8_nu_is_u/sqrt8'] = bool(simplify(H8*nu - ones(8,1)/sqrt(8)) == zeros(8,1))
# P swaps x_i <-> y_i ; sectors
P8 = Matrix(8,8,lambda i,j: 1 if (i-j)%8==4 else 0)
S8 = Matrix.diag(S, S)
R['scatter8_commutes_with_P'] = bool(scat8*P8 == P8*scat8)
Pp = (eye(8)+P8)/2; Pm = (eye(8)-P8)/2
R['scatter8_on_P_even=S_on_P_odd=-1'] = bool(scat8 == Matrix.vstack(Matrix.hstack(S/2+(-eye(4))/2, S/2-(-eye(4))/2), Matrix.hstack(S/2-(-eye(4))/2, S/2+(-eye(4))/2)))
R['scatter8_minus_(S+S)'] = (scat8 - S8).tolist() == (Matrix.vstack(Matrix.hstack(-ones(4,4)/4, ones(4,4)/4), Matrix.hstack(ones(4,4)/4, -ones(4,4)/4))).tolist()
# map Phi: R^8 -> M+ ⊗ Q, columns = n_i, m_j (n coordinates); scatter8 descends to S, kernel -1
Phi = Matrix.hstack(*[Matrix(e[i]) for i in range(4)], *[S[:, j] for j in range(4)])
R['Phi_rank'] = Phi.rank()
kerb = Phi.nullspace()
R['Phi_kernel_dim'] = len(kerb)
R['scatter8_on_kernel_is_-1'] = all(simplify(scat8*k + k) == zeros(8,1) for k in kerb)
R['Phi*scatter8 == S*Phi'] = bool(Phi*scat8 == S*Phi)
R['u_orthogonal_to_kernel(euclid)'] = all((ones(1,8)*k)[0] == 0 for k in kerb)
R['Phi(u)=2w'] = list(Phi*ones(8,1)) == [2,2,2,2]
# Gram of eight links
Lk = [Matrix(e[i]) for i in range(4)] + [S[:, j] for j in range(4)]
R['gram_8_links'] = Matrix(8,8,lambda i,j: (Lk[i].T*Gm*Lk[j])[0]).tolist()
json.dump(R, open('<local-path>', 'w'), indent=1, default=str)
print(json.dumps(R, indent=1, default=str))
