# the pocket V of E13 (run 1614 numbering) projected to M13: what is left over in M13 (complement of P_M(V))
import sys; sys.path.insert(0,'<local-path>')
import sympy as sp, itertools, json
from sympy import Matrix, Rational as R
import run as r14
res={}
C,T,cp,B=r14.pocket(13,8)
V=Matrix.hstack(*B); print('V dims',V.shape)
n=13
# M basis: nodes 9..13 free (index 8..12), E8 nodes (index 0..7) solved
C8=C.extract(list(range(8)),list(range(8)))
def vec(cr):
    c=sp.zeros(n,1)
    for k,v in enumerate(cr): c[8+k]=v
    rhs=-C.extract(list(range(8)),list(range(8,13)))*Matrix(cr)
    c8=C8.LUsolve(rhs)
    for j in range(8): c[j]=c8[j]
    return c
Nb=Matrix.hstack(*[vec([1 if k==m else 0 for k in range(5)]) for m in range(5)])
print('M basis integral',all(x.q==1 for x in Nb))
GM=Nb.T*C*Nb; print('Gram M',GM.tolist(),'det',GM.det())
# links
cand=[]
for a in itertools.product(range(-3,4),repeat=5):
    a=Matrix(a)
    if (a.T*GM*a)[0]==0 and any(a): cand.append(a)
ip=lambda u,v:(u.T*C*v)[0]
pos=[Nb*a for a in cand if all(x>=0 for x in (Nb*a))]
L=None
for combo in itertools.combinations(range(len(pos)),5):
    if all(ip(pos[i],pos[j])==-1 for i,j in itertools.combinations(combo,2)): L=[pos[i] for i in combo]; break
print('links found',L is not None)
Lm=Matrix.hstack(*L)
# projection of V onto M
PM=Nb*(GM.inv())*Nb.T*C
W=PM*V
Wgram=W.T*C*W; print('P_M(V) Gram',Wgram.tolist(),' det',Wgram.det())
# complement in M of span(W): z in M with z.W=0
zc=symbols=sp.symbols('z0:5'); zv=Nb*Matrix(zc)
eqs=list((W.T*C*zv))
sol=sp.solve(eqs,zc,dict=True)[0]; free=[s for s in zc if s not in sol]
zvec=zv.subs(sol).subs({free[0]:1}); zvec=zvec*sp.ilcm(*[sp.fraction(e)[1] for e in zvec]) 
print('complement vector z norm',ip(zvec,zvec))
# express in links
a=sp.symbols('a1:6'); eq=Lm*Matrix(a)-zvec
sa=sp.solve(list(eq),a,dict=True)[0]; avec=Matrix([sa[x] for x in a]); print('z in links a =',avec.T,' T=',sum(avec),' QE=',ip(zvec,zvec))
res['z_links']=[str(x) for x in avec]; res['z_norm']=str(ip(zvec,zvec)); res['z_T']=str(sum(avec))
# components of the link directions on the pocket projection: P_M(V) as sublattice of M: express W basis in links
sW=[]
for j in range(4):
    sol=sp.solve(list(Lm*Matrix(a)-W[:,j]),a,dict=True)[0]; sW.append([sol[x] for x in a])
print('P_M(V) basis in link coords:'); 
for r in sW: print(r)
res['PMV_links']=[[str(x) for x in r] for r in sW]
res['PMV_gram']=Wgram.tolist(); res['PMV_det']=str(Wgram.det())
# is z in E12's M? (a5 = 0 in some labelling?) check against permutation: which of z's coords equal
json.dump(res,open('<local-path>','w'),indent=1,default=str)
