import sys, itertools, sympy as sp
sys.path.insert(0,'<local-path>')
from tower import e8
b=tuple(-x for x in (1,0,0,3,0,2,0,1))
print('b.b=',e8.pair(b,b))
def T_of(order):
    def T(v):
        for j in order: v=e8.mirror_node(j,v)
        return v
    return T
res={}
for order in [list(range(8)),list(range(7,-1,-1)),[0,3,5,7,2,1,4,6][:8],[2,0,3,1,4,5,6,7]]:
    T=T_of(order); vs=[b]
    for _ in range(7): vs.append(T(vs[-1]))
    d=sp.Matrix(vs).det(); res[str(order)]=int(d)
    # also is it a Coxeter element: order of T
    v=e8.node(1); w=v
    for n in range(1,61):
        w=T(w)
        if w==v: break
    print(order,'det of b,Tb,..,T^7 b =',d,' order on a node vector divides',n)
# index of the full orbit lattice under W: compute lattice spanned by T^k b for k in 0..29 via Smith/HNF
T=T_of(list(range(8))); vs=[b]
for _ in range(29): vs.append(T(vs[-1]))
M=sp.Matrix(vs)
from sympy.matrices.normalforms import smith_normal_form
print('Smith diag of the 30 vectors T^k b:',[smith_normal_form(M,domain=sp.ZZ)[i,i] for i in range(8)])
