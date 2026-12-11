import sympy as sp, itertools, json
from sympy import Matrix, Rational as R, sqrt, symbols, simplify, eye, ones, zeros
res={}
q=5
J=ones(q,q)
GE=eye(q)-J                 # E13 form on link coefficients
GW=eye(q)-R(2,q)*J          # walk's form
# simplex vectors in R^4 (x3,y): s_i = (eps_i/2, -1/(2 sqrt5)), s_5=(0,0,0,2/sqrt5)
s5=sqrt(5)
eps=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
S=[Matrix([R(e[0],2),R(e[1],2),R(e[2],2),-1/(2*s5)]) for e in eps]+[Matrix([0,0,0,2/s5])]
Sm=Matrix.hstack(*S)       # 4x5
G4=sp.simplify(Sm.T*Sm)
print('s_i.s_j'); sp.pprint(G4)
res['sum_s']=str(sp.simplify(Sm*ones(5,1)).T)
res['ssT_sum_is_identity']=bool(sp.simplify(Sm*Sm.T)==eye(4))
print('sum s s^T =',sp.simplify(Sm*Sm.T))
# identity sum a^2 = |x|^2 + T^2/5
a=Matrix(symbols('a1:6'))
T=sum(a); x=Sm*a
iden=sp.simplify(a.dot(a)-(x.dot(x)+T**2/5)); print('sum a^2-|x|^2-T^2/5 =',iden)
res['identity_residual']=str(iden)
QE=sp.expand(a.T*GE*a)[0]; QW=sp.expand(a.T*GW*a)[0]
print('QE-(|x|^2-4/5T^2)=',sp.simplify(QE-(x.dot(x)-R(4,5)*T**2)))
print('QW-(|x|^2-1/5T^2)=',sp.simplify(QW-(x.dot(x)-R(1,5)*T**2)))
# speeds: single link: |x|^2/T^2
print('single link |x|^2=',sp.simplify(S[0].dot(S[0])),' speed E13 null=2/sqrt5; walk c=1/sqrt5')
# GW identities
Smat=R(2,q)*J-eye(q)
print('GW=-S',GW==-Smat,'  GW^2=1',sp.simplify(GW*GW)==eye(5),' S^2=1',sp.simplify(Smat*Smat)==eye(5))
res['GW_eq_minus_S']=bool(GW==-Smat); res['GW_sq_1']=bool(GW*GW==eye(5))
# E12 hyperplane a5=0 ; projection of links to x3, y
print('x3,y of each link:'); 
for i in range(5): print(i+1,[str(v) for v in S[i]])
# y coordinate formula
y=x[3]; print('y =',sp.simplify(y.subs(a[4],a[4])))
print('y - (5 a5 - T)/(2 sqrt5) =',sp.simplify(y-(5*a[4]-T)/(2*s5)))
# orth complement of M12 (span n1..n4) in E13 form and in walk form
c=symbols('c1:6')
Y=Matrix(c)
eqE=[(Matrix([1 if k==j else 0 for k in range(5)]).T*GE*Y)[0] for j in range(4)]
solE=sp.solve(eqE,c[:4],dict=True)[0]; print('E-orth y:',solE)
yE=Matrix([solE.get(ci,ci) for ci in c]).subs(c[4],-3); print(yE.T, ' QE=',(yE.T*GE*yE)[0],' QW=',(yE.T*GW*yE)[0],' T=',sum(yE))
eqW=[(Matrix([1 if k==j else 0 for k in range(5)]).T*GW*Y)[0] for j in range(4)]
solW=sp.solve(eqW,c[:4],dict=True)[0]; print('W-orth y:',solW)
yW=Matrix([solW.get(ci,ci) for ci in c]).subs(c[4],1); print(yW.T,' QE=',(yW.T*GE*yW)[0],' QW=',(yW.T*GW*yW)[0],' T=',sum(yW))
res['yE']=[str(v) for v in yE]; res['yE_QE']=str((yE.T*GE*yE)[0]); res['yE_T']=str(sum(yE))
res['yW']=[str(v) for v in yW]; res['yW_QE']=str((yW.T*GE*yW)[0]); res['yW_QW']=str((yW.T*GW*yW)[0])
# signature of GE,GW and of the lattice M13
print('eig GE',[sp.nsimplify(e) for e in GE.eigenvals()]); print('eig GW',list(GW.eigenvals()))
# QE on (T, x3, y) coordinates:
T_,X3,Yc=symbols('T X3 Y',real=True)
print('QE = |x3|^2 + y^2 - 4/5 T^2 ; QW = |x3|^2+y^2 - 1/5 T^2')
# projections of links to 3 space: tetrahedron with |s|^2 = 3/4, and zero
print('3D projections |s_i^par|^2:',[sp.simplify(sum(v**2 for v in S[i][:3])) for i in range(5)])
print('y comps:',[str(S[i][3]) for i in range(5)])
res['proj3_sq']=[str(sp.simplify(sum(v**2 for v in S[i][:3]))) for i in range(5)]
res['ycomp']=[str(S[i][3]) for i in range(5)]
# ---- Task 3: pair counts dictionary h_AB -> P_ij = s_i^A s_j^B h_AB (gauge B: lapse, shift fixed)
idx=[(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]
pairs=list(itertools.combinations(range(5),2))
def hmat(vals):
    H=zeros(4,4)
    for (A,B),v in zip(idx,vals):
        H[A,B]=v; H[B,A]=v
    return H
hs=symbols('h0:10'); H=hmat(hs)
P=[sp.expand((S[i].T*H*S[j])[0]) for (i,j) in pairs]
Mmap=Matrix([[sp.diff(p,h) for h in hs] for p in P])
print('det of map h_AB (10) -> P_ij (10) :',sp.simplify(Mmap.det()))
res['det_map_h_to_P']=str(sp.simplify(Mmap.det()))
# which P's involve only g_ay,g_yy: pairs with link 5
for (i,j),p in zip(pairs,P):
    if j==4: print((i+1,j+1),sp.simplify(p))
# inverse dictionary
Minv=Mmap.inv()
hP=[sp.simplify(sum(Minv[k,m]*symbols('P%d'%m) for m in range(10))) for k in range(10)]
for (A,B),e in zip(idx,hP): print('h',A,B,'=',e)
res['inverse']={'h%d%d'%(A,B):str(e) for (A,B),e in zip(idx,hP)}
json.dump(res,open('<local-path>','w'),indent=1)
