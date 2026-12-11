import sys, random, json
sys.path.insert(0,'<local-path>')
import io, contextlib
buf=io.StringIO()
with contextlib.redirect_stdout(buf):
    import importlib.util as iu
    sp_=iu.spec_from_file_location('r22','<local-path>'); R=iu.module_from_spec(sp_); sp_.loader.exec_module(R)
from sympy import Matrix, eye, Rational
Gram=R.Gram; D=R.D; n=R.n; C8=R.C8; bvec=R.bvec; rootsE8=R.rootsE8; e12=R.e12
# 1. b orthogonal to 28 roots, rank 7 of their span, primitive, norm 30
orth=[r for r in rootsE8 if Gram(r,bvec)==0]
print("roots orth to b:",len(orth)," rank:",Matrix.hstack(*orth).rank(), " b.b",Gram(bvec,bvec))
# 2. is b the sum of the ring of the top root under T8 ?
from sympy import gcd
T8=R.T8
th=Matrix([2,3,4,6,5,4,3,2]); s=sum((T8**k*th for k in range(30)),Matrix([0]*8))
print("sum_k T8^k theta =",list(s.T)," b =",list(R.b8.T))
# E8 part along words: e shift in Z b ?
random.seed(3); ok=True
def split(v):
    p=Matrix([Gram(v,e12(i)) for i in range(1,9)]); ec=R.G8i*p; e=Matrix(list(ec)+[0]*4); return v-e,e
for t in range(200):
    word=[random.randrange(4)*random.choice([1,-1]) for _ in range(random.randint(1,6))]
    M=eye(12); 
    for w in word: M=(D[w] if w>=0 else D[-w].inv())*M if False else M
    M=eye(12)
    for _ in range(random.randint(1,6)):
        j=random.randrange(4); M=(D[j] if random.random()<.5 else D[j].inv())*M
    xv=n[random.randrange(4)]*random.randint(-2,2)+random.choice(rootsE8)
    m0,e0=split(xv); m1,e1=split(M*xv)
    d=e1-e0
    k=[d[i]/bvec[i] for i in range(8) if bvec[i]!=0]
    ok&= len(set(k))==1 and all(d[i]==k[0]*bvec[i] for i in range(8)) and k[0].q==1
print("e-shift always an integer multiple of b:",ok)
# M-part of D_j on general m with n1 pairing; explicit table for D_1 on n_1..n_4 with e: m'
e=rootsE8[7]
for jj in range(4):
    m1,e1=split(D[0]*(n[jj]+e)); 
    k=[ (m1[i]) for i in range(12)]
    # express m1 in n basis
    Gl=Matrix([[Gram(a,c) for c in n] for a in n]); pr=Matrix([Gram(m1,a) for a in n]); kk=Gl.inv()*pr
    print("D1(n_%d+e), e.b=%d: M coefficients %s, e'-e = %s*b"%(jj+1,Gram(e,bvec),list(kk.T),[ (e1-e)[i]/bvec[i] for i in range(8) if bvec[i]!=0][0]))
# translation action on one-link: D_1^k (n_2 + e)
x0=n[1]+e
for k in range(1,4):
    m,ee=split(D[0]**k*x0); Gl=Matrix([[Gram(a,c) for c in n] for a in n]); kk=Gl.inv()*Matrix([Gram(m,a) for a in n])
    print("D1^%d (n2+e): M coeff"%k,list(kk.T),"e shift", [(ee-e)[i]/bvec[i] for i in range(8) if bvec[i]!=0][0])
