from lib import *
import time, random
x = sp.symbols('x')
for N,h in [(9,5),(13,8),(21,8),(18,12)]:
    t=time.time()
    C,Fm,Gm,T = FG(N)
    Phi = sp.Poly(sp.cyclotomic_poly(h, x), x)
    A = sp.zeros(N,N)
    Tk = sp.eye(N)
    coeffs = Phi.all_coeffs()[::-1]
    for c in coeffs:
        A += c*Tk; Tk = Tk*T
    K = int_kernel(A)
    Kr = lll_gram(K, C)
    G = gram_of(Kr, C)
    print(N,h,len(K),"Gram",G.tolist(),"det",G.det(),"sig",signature(G),round(time.time()-t,1))
    # sanity decomposition
    for _ in range(3):
        v=[random.randint(-3,3) for _ in range(N)]
        e,a,Tt=split(v,N)
        vv=sp.Matrix(v); n2=(vv.T*C*vv)[0,0]
        qe,qw,xx=Qlink(a)
        assert n2==e8norm(e)+qe, (n2,e8norm(e),qe)
