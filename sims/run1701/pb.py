import sys, json, itertools, math
sys.path.insert(0,'<local-path>')
from lib import *
import numpy as np
R = {}
def fl(x): return float(x)
rows = []
for i in range(4):
    y, a = split(Bm[:, i])
    y = sp.Matrix(y); a = sp.Matrix(a)
    E8part = Basis[:, :8]*y
    Mpart = Basis[:, 8:]*a
    nE8 = form(E8part); nM = form(Mpart)
    Tl = sum(a)
    QE = sum(x*x for x in a) - Tl**2
    QW = sum(x*x for x in a) - sp.Rational(2, q)*Tl**2
    rows.append(dict(i=i, y_E8_rootcoords=list(y), a_links=list(a), E8_norm=nE8, link_QE=QE, T=Tl, link_QW=QW, total=form(Bm[:, i]), check=nE8+nM))
for r in rows: print(r)
R['basis_split'] = [{k: (str(v) if not isinstance(v, list) else [str(x) for x in v]) for k, v in r.items()} for r in rows]
# whole V: Gram of the E8 projection and the M projection (4x4), signatures
Ys = sp.Matrix.hstack(*[sp.Matrix(split(Bm[:, i])[0]) for i in range(4)])   # 8x4
As = sp.Matrix.hstack(*[sp.Matrix(split(Bm[:, i])[1]) for i in range(4)])   # 10x4
G8 = Ys.T*E8C*Ys
Gm = As.T*(Nmat.T*C*Nmat)*As
print('E8 proj gram', G8, 'det', G8.det(), 'eig', [sp.N(e) for e in G8.eigenvals()])
print('M proj gram', Gm, 'det', Gm.det())
ev = np.linalg.eigvalsh(np.array(Gm.tolist(), dtype=float))
print('M proj eig', ev, 'E8 proj eig', np.linalg.eigvalsh(np.array(G8.tolist(), dtype=float)))
assert G8+Gm == Gram
R['E8proj_gram'] = G8.tolist(); R['Mproj_gram'] = Gm.tolist()
R['E8proj_det'] = str(G8.det()); R['Mproj_det'] = str(Gm.det())
R['E8proj_rank'] = G8.rank(); R['Mproj_rank'] = Gm.rank()
R['Mproj_eigs'] = [float(x) for x in ev]
R['E8proj_eigs'] = [float(x) for x in np.linalg.eigvalsh(np.array(G8.tolist(), dtype=float))]
# time functional: T(v) = sum a_k  on V
Tfun = sp.Matrix([[sum(As[:, j])] for j in range(4)])  # 4x1 values
R['T_on_basis'] = list(Tfun)
# overlaps: projection norms of named vectors onto V
def pn(vec): return proj_sq(vec)
n1 = n_vec(1)
theta18 = sp.Matrix(THETA+[0]*10)
om6 = E8C.inv()[:, 5]          # fundamental weight of node 6 in root coordinates
om6v = sp.Matrix(list(om6)+[0]*10)
Ntheta = sp.Matrix([6,9,12,18,15,12,8,4]+[0]*10)
assert list(om6) == [6,9,12,18,15,12,8,4], list(om6)
R['named_projection_sq'] = {}
for name, vec in [('n_1', n1), ('theta', theta18), ('omega_6', om6v), ('e_7', E(7)), ('e_8', E(8)), ('e_9 (closing)', E(9)), ('w (sum n_i)', sum([n_vec(k) for k in range(1, 11)], sp.zeros(N, 1)))]:
    R['named_projection_sq'][name] = (str(pn(vec)), str(form(vec)))
    print(name, 'proj sq', pn(vec), 'norm', form(vec))
for k in range(1, 11):
    print('n_%d' % k, pn(n_vec(k)), 'pairings with b', list((Bm.T*C*n_vec(k))))
# nodes: pairing of the basis with each simple root e_i (i=1..18)
pair = (Bm.T*C*sp.Matrix.hstack(*[E(i) for i in range(1, N+1)]))
print('pairings with simple roots (rows b_i):'); print(pair)
R['pairings_with_simple_roots'] = pair.tolist()
R['coordinate_at_node7_zero'] = all(Bm[6, i] == 0 for i in range(4))
R['pairing_with_e7_zero'] = all(pair[i, 6] == 0 for i in range(4))
# node weights: coefficient pattern on nodes
print('coordinates b_i by node:'); print(Bm.T)
# E6 (nodes 1..6) and A11 (nodes 8..18) components
idx_E6 = list(range(0, 6)); idx_A11 = list(range(7, 18))
def comp_norm(v, idx):
    vv = sp.zeros(N, 1)
    for i in idx: vv[i] = v[i]
    return form(vv)
print('E6 / A11 part norms of the 12 shortest vectors:')
Sn = np.array(sp.Matrix(R and [[0]]).tolist()) if False else None
# E6 and A11 and the commutant A2 of E6 in E8
rootsE8 = e8.ROOTS
orth_E6 = [r for r in rootsE8 if all(e8.pair(r, e8.node(j)) == 0 for j in range(6))]
R['roots_orthogonal_to_E6_nodes1to6'] = len(orth_E6)
print('commutant roots', len(orth_E6))
# simple roots of the commutant: e_8 and -theta
chk = [e8.pair(e8.node(7), e8.node(j)) for j in range(6)], [e8.pair(tuple(-x for x in THETA), e8.node(j)) for j in range(6)]
print('e8 and -theta pair with nodes 1..6:', chk)
print('pair(e8,-theta) =', e8.pair(e8.node(7), tuple(-x for x in THETA)))
print('A2(7,8) vs E6(1..6): pair(e7,e6)=', e8.pair(e8.node(6), e8.node(5)))
# is span(e7,e8) = commutant? Intersect roots
a278 = {e8.node(6), e8.node(7), e8.add(e8.node(6), e8.node(7)), e8.neg(e8.node(6)), e8.neg(e8.node(7)), e8.neg(e8.add(e8.node(6), e8.node(7)))}
R['A2_78_equals_commutant'] = a278 == set(orth_E6)
print('A2(7,8)==commutant of E6:', a278 == set(orth_E6), ' overlap', len(a278 & set(orth_E6)))
# V as E6 + A11 parts: project each basis vector
for i in range(4):
    print('b%d: E6 part %s, A11 part %s' % (i, comp_norm(Bm[:, i], idx_E6), comp_norm(Bm[:, i], idx_A11)))
# E6 and A11 sub-lattice Gram of the projections of V
def part(idx):
    cols = []
    for i in range(4):
        v = sp.zeros(N, 1)
        for k in idx: v[k] = Bm[k, i]
        cols.append(v)
    P = sp.Matrix.hstack(*cols)
    return P.T*C*P
GE6 = part(idx_E6); GA11 = part(idx_A11)
print('E6 part gram', GE6, GE6.det(), 'A11 part gram', GA11, GA11.det())
R['E6part_gram'] = GE6.tolist(); R['A11part_gram'] = GA11.tolist()
R['E6part_det'] = str(GE6.det()); R['A11part_det'] = str(GA11.det())
# T on E6 and A11 separately: is T_E6 the bipartite Coxeter of E6? T acts on V with s7 fixing it.
# E8-part components: decompose a (E8 part) into E6 (nodes 1..6 span) and the A2 commutant span
def e8part_vec(i): return Basis[:, :8]*sp.Matrix(split(Bm[:, i])[0])
E6span = sp.Matrix.hstack(*[E(j) for j in range(1, 7)])
A2comm = sp.Matrix.hstack(E(8), sp.Matrix(list(map(lambda x: -x, THETA))+[0]*10))
for i in range(4):
    a = e8part_vec(i)
    # orthogonal projection on E6 span: (E6span^T C a)
    Gm6 = E6span.T*C*E6span
    c6 = Gm6.inv()*E6span.T*C*a
    p6 = E6span*c6
    Ga = A2comm.T*C*A2comm
    ca = Ga.inv()*A2comm.T*C*a
    pa = A2comm*ca
    print('b%d: E8 part norm %s; E6 comp %s; A2(8,closing) comp %s; sum %s' % (i, form(a), form(p6), form(pa), form(p6)+form(pa)))
Q_E6A2 = []
# total over V: trace of projector
def pr(span, M_):  # M_ = 18x4
    Gs = span.T*C*span
    X = Gs.inv()*span.T*C*M_
    return (span*X)
p6 = pr(E6span, Basis[:, :8]*Ys); pa = pr(A2comm, Basis[:, :8]*Ys)
G6V = p6.T*C*p6; GaV = pa.T*C*pa
print('E8-part split: Gram of E6 comp', G6V, 'det', G6V.det(), '; A2 comp', GaV, 'rank', GaV.rank(), 'trace', G6V.trace(), GaV.trace(), 'E8 total', G8.trace())
R['E8part_E6_comp_trace'] = str(G6V.trace()); R['E8part_A2comp_trace'] = str(GaV.trace()); R['E8part_total_trace'] = str(G8.trace())
R['E8part_A2comp_rank'] = GaV.rank(); R['E8part_E6comp_rank'] = G6V.rank()
# nodes 7,8 span (A2 of the family cycle P)
A278 = sp.Matrix.hstack(E(7), E(8))
pa78 = pr(A278, Basis[:, :8]*Ys)
print('A2(7,8)-span comp of E8 part:', (pa78.T*C*pa78))
open('<local-path>', 'w').write(json.dumps(R, indent=1, default=str))
