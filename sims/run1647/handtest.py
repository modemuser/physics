import sys, json; sys.path.insert(0,'<local-path>')
from scanE import Phi,S1
from scan import *
rng=np.random.default_rng(11)
def spec(U): return np.sort(np.angle(np.linalg.eigvals(U)))
def dist(a,b):
    # matching distance of two phase multisets on the circle
    import scipy.optimize as so
    A=np.exp(1j*a); B=np.exp(1j*b)
    C=np.abs(A[:,None]-B[None,:]); r,c=so.linear_sum_assignment(C); return C[r,c].max()
out={}
for name,mk in [
 ("C: S^(1/3) per third",lambda o,k: variantC(S1(1/3),o)(k)),
 ("b: Phi(pi/4)/3 and S^(1/3) per third",lambda o,k:(lambda M:M)(np.linalg.multi_dot([G(o[2],k)@Phi(np.pi/12)@S1(1/3),G(o[1],k)@Phi(np.pi/12)@S1(1/3),G(o[0],k)@Phi(np.pi/12)@S1(1/3)]))),
 ("coin(0,pi/2,-pi/2)^(1/3) per third",lambda o,k: variantC(coin_op(0,np.pi/2,-np.pi/2,0,1/3) if False else coin_op(0,0,np.pi/2,-np.pi/2,1/3),o)(k)),
 ("coin(0,pi,pi/2,-pi/2)^(1/3) per third",lambda o,k: variantC(coin_op(0,np.pi,np.pi/2,-np.pi/2,1/3),o)(k)),
]:
    m=0
    for _ in range(20):
        k=rng.uniform(-1.5,1.5,3)
        base=spec(mk((0,1,2),k))
        for o in [(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]:
            m=max(m,dist(base,spec(mk(o,k))))
    out[name]=m; print(name,"max spectral difference across the 6 orders (random k up to 1.5):%.3e"%m)
json.dump(out,open('<local-path>','w'))
