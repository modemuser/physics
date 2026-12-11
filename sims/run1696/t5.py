import sympy as sp, numpy as np, json, itertools
from sympy import I, Matrix, eye, simplify, expand
R={}
s=[Matrix([[0,1],[1,0]]),Matrix([[0,-I],[I,0]]),Matrix([[1,0],[0,-1]])]
p=sp.symbols('p0:4'); q=sp.symbols('q0:4',real=True)   # use real symbols for re/im: psi_j = x_j + i y_j
x=sp.symbols('x0:4',real=True); y=sp.symbols('y0:4',real=True)
psi=[x[j]+I*y[j] for j in range(4)]
Psi=psi[0]*eye(2)-I*sum((psi[a+1]*s[a] for a in range(3)),sp.zeros(2))
Psid=Psi.H
def rho(i,j): return psi[i]*sp.conjugate(psi[j])
Re=lambda i,j: sp.expand(sp.re(sp.expand(rho(i,j)))) if False else sp.expand((rho(i,j)+rho(j,i))/2)
Im=lambda i,j: sp.expand((rho(i,j)-rho(j,i))/(2*I))
n=sp.expand((Psid*Psi).trace()/2)
chiL=Psi*Psid; chiR=Psid*Psi
vL=[sp.expand((s[a]*chiL).trace()/2) for a in range(3)]
vR=[sp.expand((s[a]*chiR).trace()/2) for a in range(3)]
t=[[sp.expand((Psid*s[a]*Psi*s[b]).trace()) for b in range(3)] for a in range(3)]   # <sigma_a x sigma_b^T>
print('n =',sp.simplify(n-sum(abs(1)*0 for _ in [0])), ' = sum |psi|^2 ?',sp.simplify(n-sum(psi[j]*sp.conjugate(psi[j]) for j in range(4))))
cyc=[(0,1,2),(1,2,0),(2,0,1)]
# v_L, v_R in terms of Im rho
for a,(A,B,C) in enumerate(cyc):
    eL=sp.simplify(vL[a]-(-2*(Im(0,A+1)+Im(B+1,C+1)))); eR=sp.simplify(vR[a]-(-2*(Im(0,A+1)-Im(B+1,C+1))))
    print('v_L,v_R components check',a,eL,eR)
# t_ab in terms of Re rho: express t_ab as linear combos of Re(i,j) (i<=j) -> solve
R_syms=sp.symbols('r00 r11 r22 r33 r01 r02 r03 r12 r13 r23',real=True)
pairs=[(0,0),(1,1),(2,2),(3,3),(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
Reexp=[sp.expand((rho(i,j)+rho(j,i))/2) for (i,j) in pairs]
def decompose(expr):
    # expr is a quadratic form in x,y real; solve for coefficients c_k with expr = sum c_k Reexp_k
    cs=sp.symbols('c0:10'); eq=sp.expand(expr-sum(c*r for c,r in zip(cs,Reexp)))
    poly=sp.Poly(eq,*x,*y); sol=sp.solve(poly.coeffs(),cs,dict=True)
    return sol[0] if sol else None
names=['r00','r11','r22','r33','r01','r02','r03','r12','r13','r23']
def show(expr):
    s_=decompose(expr)
    if s_ is None: return 'NOT in Re rho'
    return ' + '.join('%s*%s'%(s_.get(sp.Symbol('c%d'%k),0),names[k]) for k in range(10) if s_.get(sp.Symbol('c%d'%k),0)!=0)
tt={}
for a in range(3):
    for b in range(3):
        tt['t%s%s'%('xyz'[a],'xyz'[b])]=show(t[a][b]); print('t_%s%s ='%('xyz'[a],'xyz'[b]),tt['t%s%s'%('xyz'[a],'xyz'[b])])
R['t_ab in terms of Re rho_ij (rho_ij = psi_i psi_j*, links 0..3 = quaternion components 1,e_x,e_y,e_z)']=tt
R['n']='sum |psi_i|^2 = r00+r11+r22+r33 (tr chi = 2n)'
json.dump(R,open('res5.json','w'),indent=1)
# symmetric/antisymmetric parts
print('antisym t_[yz] = (t_yz - t_zy)/2 =',show(sp.expand((t[1][2]-t[2][1])/2)))
print('sym t_(yz) = (t_yz + t_zy)/2 =',show(sp.expand((t[1][2]+t[2][1])/2)))
print('trace t =',show(sp.expand(t[0][0]+t[1][1]+t[2][2])))
