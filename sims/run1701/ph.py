import sys, json
sys.path.insert(0,'<local-path>')
from lib import *
R = {}
Ys = sp.Matrix.hstack(*[sp.Matrix(split(Bm[:, i])[0]) for i in range(4)])   # 8x4
span8 = Ys
rk = span8.rank()
inside = [r for r in e8.ROOTS if sp.Matrix.hstack(span8, sp.Matrix(r)).rank() == rk]
print('6 roots in span of E8 proj:', inside)
# which are they: pairings with nodes
Gr = sp.Matrix([[e8.pair(a, b) for b in inside] for a in inside]); print(Gr)
# types: A2 count
print('rank of span', sp.Matrix([list(r) for r in inside]).rank())
# D5 (nodes 1-5) and SU(4) commutant (e7,e8,-theta); E8 part traces
def trace_proj(span_cols):
    Sp = sp.Matrix.hstack(*span_cols)
    Gs = Sp.T*E8C*Sp
    X = Gs.inv()*Sp.T*E8C*Ys
    Pr = Sp*X
    return (Pr.T*E8C*Pr).trace(), (Pr.T*E8C*Pr).rank()
e8n = lambda j: sp.Matrix(list(e8.node(j-1)))
th = sp.Matrix(THETA)
for name, cols in [('D5 nodes1-5', [e8n(j) for j in range(1, 6)]), ('SU4 commutant (e7,e8,-theta)', [e8n(7), e8n(8), -th]),
                   ('E6 nodes1-6', [e8n(j) for j in range(1, 7)]), ('A2 commutant (e8,-theta)', [e8n(8), -th]),
                   ('A2 family nodes 7,8', [e8n(7), e8n(8)]), ('node 2 (weak root)', [e8n(2)]), ('nodes 1,3 (colour)', [e8n(1), e8n(3)])]:
    t, rkk = trace_proj(cols); print(name, 'trace of E8-part Gram in it', t, 'rank', rkk)
    R[name] = [str(t), rkk]
# SU(2)_weak (node 2) component of each basis vector E8 part
G8 = Ys.T*E8C*Ys
print('pairing of E8 parts with node 2 (weak):', [ (Ys[:, i].T*E8C*e8n(2))[0] for i in range(4)])
json.dump(R, open('<local-path>', 'w'), indent=1)
