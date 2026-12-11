"""Run 1627: the day as a null rotation. Exact (sympy)."""
import sys, io, contextlib, json, random, itertools
sys.path.insert(0,'<local-path>')
buf=io.StringIO()
with contextlib.redirect_stdout(buf):
    import importlib.util as iu
    sp_=iu.spec_from_file_location('r22','<local-path>'); R=iu.module_from_spec(sp_); sp_.loader.exec_module(R)
import sympy as sp
from sympy import Matrix, eye, zeros, Rational, symbols, factor, sqrt
x=symbols('x')
Gram=R.Gram; D=R.D; n=R.n; C12=R.C12; bvec=R.bvec; rootsE8=R.rootsE8
OUT={}
def P(*a): print(*a, flush=True)
def split(v): return R.split(v)
def ncoef(m):
    Gl=Matrix([[Gram(a,c) for c in n] for a in n]); return list((Gl.inv()*Matrix([Gram(m,a) for a in n])))
# ---------- 1. D = exp(X)
dl=[-n[j] for j in range(4)]
def Xmat(j):
    # X x = -(x.b) delta + (x.delta) b ; as matrix in simple-root coords: -delta b^T C + b delta^T C
    return -dl[j]*(bvec.T*C12) + bvec*(dl[j].T*C12)
for j in range(4):
    X=Xmat(j); I=eye(12)
    assert X**3==zeros(12,12) and X**2!=zeros(12,12)
    assert D[j]==I+X+X**2/2
    for k in range(0,7): assert D[j]**k==I+k*X+Rational(k*k,2)*X**2
    # X^2 x = -30 (x.delta) delta
    xv=Matrix([random.randint(-4,4) for _ in range(12)])
    assert X**2*xv==-30*Gram(xv,dl[j])*dl[j]
P("1. D_j = exp(X_j), X_j^3=0, X_j^2!=0, D_j^k = 1+kX+k^2/2 X^2 (k=0..6), X^2 x = -30 (x.delta) delta: all four j OK")
OUT['exp']=True
# block formula on random m,e (general, non-root): check D^k (m+e) = m + (k e.b + 15 a k^2) n_1 + e + k a b  (j=1), a = m.delta
random.seed(7)
ok=True
for t in range(200):
    m=sum((random.randint(-3,3)*n[i] for i in range(4)),zeros(12,1)); e=Matrix([random.randint(-3,3) for _ in range(8)]+[0]*4)
    # e is given in coords with E8 part only; is it in E8 root lattice coords? yes simple-root coords
    for j in range(4):
        a=Gram(m,dl[j]); eb=Gram(e,bvec); k=random.randint(0,6)
        pred=m+(k*eb+15*a*k*k)*(-dl[j])+e+k*a*bvec
        ok&= (D[j]**k*(m+e)==pred)
P("1b. block formula m_k = m + (k e.b + 15 a k^2)(-delta), e_k = e + k a b, a = m.delta conserved: ",ok)
OUT['block_formula']=bool(ok)
# ---------- 2. 3-space (n1,n2,b)
s2=sqrt(2); s30=sqrt(30)
tau=(n[0]+n[1])/s2; sig=(n[1]-n[0])/s2; yb=bvec/s30
B=[tau,sig,yb]
Gm=Matrix(3,3,lambda i,j: sp.simplify(Gram(B[i],B[j]))); P("Gram of (tau,sigma,y):",Gm.tolist())
# coordinates of D1 B_i in basis B (B orthonormal-ish metric diag(-1,1,1)): c_j = g_jj * (v . B_j)
def coords(v): return Matrix([sp.simplify(Gram(v,B[i])*Gm[i,i]) for i in range(3)])
M3=Matrix.hstack(*[coords(D[0]*B[i]) for i in range(3)]); M3=sp.simplify(M3)
P("D_1 on (tau,sigma,y) [columns = images]:"); P(M3)
assert sp.simplify(M3.T*Gm*M3-Gm)==zeros(3,3)
P("charpoly:",factor(M3.charpoly(x).as_expr()), " (M3-1)^2 !=0, (M3-1)^3 ==0:", (M3-eye(3))**3==zeros(3,3), (M3-eye(3))**2!=zeros(3,3))
OUT['D1_3x3']=str(M3.tolist())
# per-day: k days parameter p = k sqrt(30): D^k in (tau,sigma,y) is the standard null rotation with parameter k sqrt30
# ---------- 2b. mass^2(k)
def Q_M_of(v):
    m,e=split(v); return Gram(m,m)
random.seed(3); ok=True; rows=[]
for t in range(60):
    m=sum((random.randint(0,3)*n[i] for i in range(4)),zeros(12,1)); e=Matrix([random.randint(-3,3) for _ in range(8)]+[0]*4)
    xv=m+e; a=Gram(m,dl[0]); eb=Gram(e,bvec); xx=Gram(xv,xv)
    m0=-Gram(m,m)   # mass^2_0 = -Q_M(m)
    for k in range(0,5):
        yk=D[0]**k*xv; mk,ek=split(yk)
        ok&= (-Gram(mk,mk)== m0+2*k*a*eb+30*a*a*k*k)
        ok&= (Gram(ek,ek)-Gram(yk,yk)==-Gram(mk,mk))
        ok&= (Gram(yk,yk)==xx)
P("2b. mass^2(k) = -Q_M(m_k) = mass^2_0 + 2k a (e.b) + 30 a^2 k^2, x.x invariant:",ok)
OUT['mass2_formula']=bool(ok)
# (1,1,1,0) vs (0,1,1,1)
for ks in [(1,1,1,0),(0,1,1,1),(1,0,1,1)]:
    m=sum((ks[i]*n[i] for i in range(4)),zeros(12,1))
    P("   m=",ks,"Q_M(m)=",Gram(m,m)," a=m.delta_1=",Gram(m,dl[0]))
# Bargmann form: with p=e, E=c (n_1 coefficient), mass a, v=k b: E_k - E_0 = v.p + (1/2) a v^2 ; p_k = p + a v
OUT['galilean']="e_k = e + a (k b); c_k - c_0 = (k b).e + (1/2) a (k b).(k b); with b.b=30"
# ---------- 3. relative
# same m different e: difference of two states after k days
m=n[1]+n[2]; e1=rootsE8[3]; e2=rootsE8[50]
d=D[0]**3*(m+e1)-D[0]**3*(m+e2)
dm,de=split(d); P("3. same m, e,e': M-part of separation after 3 days:",ncoef(dm)," (initial M-part 0), linear in k: k (e-e').b =",3*Gram(e1-e2,bvec))
# ---------- 4. four days, products
Pm={}
P4=None
perms=list(itertools.permutations(range(4)))
cps={}
for p in perms:
    M=eye(12)
    for j in p: M=D[j]*M
    cps[p]=factor(M.charpoly(x).as_expr())
distinct={}
for p,c in cps.items(): distinct.setdefault(str(c),[]).append(p)
P("4. D_j D_k charpolys:", {(i,j):str(factor((D[i]*D[j]).charpoly(x).as_expr())) for i in range(4) for j in range(4) if i<j and True})
P("   charpoly of the 24 orderings of D1..D4: ",len(distinct),"distinct")
for c,ps in distinct.items(): P("    ",c,"  x",len(ps),"orderings e.g.",ps[0])
OUT['four_charpolys']={c:len(ps) for c,ps in distinct.items()}
Pm=D[3]*D[2]*D[1]*D[0]   # D1 first
# cyclic shifts conjugate; test equal charpoly of reversed order
P("   trace of product:",Pm.trace())
# fixed vectors
ns=(Pm-eye(12)).nullspace(); P("   dim fixed space of P=D4D3D2D1:",len(ns))
# is any fixed vector timelike/null? Gram on nullspace
Fm=Matrix.hstack(*ns); GF=Fm.T*C12*Fm; P("   Gram on fixed space eigen:",GF.eigenvals())
w=sum(n,zeros(12,1))
P("   w.w =",Gram(w,w)," a_j = -w.n_j:",[-Gram(w,n[j]) for j in range(4)])
# action on w and on rest states m=k w, e=0 under the cycle
st=w
mass=[]; ee=[]
cur=w
traj=[]
for c in range(0,9):
    m,e=split(cur); traj.append((c,-Gram(m,m),Gram(e,e),ncoef(m),[Gram(e,bvec)]))
    cur=Pm*cur
for t in traj: P("   cycle",t[0],"mass^2=-Q_M(m)=",t[1]," e.e=",t[2]," M coeffs",t[3]," e.b",t[4])
r=[Rational(traj[i+1][1],traj[i][1]) for i in range(1,8)]
P("   ratios of mass^2 successive cycles:",[float(v) for v in r])
OUT['rest_cycle']=[(t[0],int(t[1]),int(t[2])) for t in traj]
# eigenvalues of P
cpP=Pm.charpoly(x).as_expr(); P("   charpoly P =",factor(cpP))
OUT['P_charpoly']=str(factor(cpP))
