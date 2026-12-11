from common import *
from lib8 import twisted_null, hyperoct
import itertools
def tvec(a,sign):
    v=Q(U0,np.eye(4)[a+1]); return np.r_[v,sign*v]/np.sqrt(2)
rng=np.random.default_rng(2); ks=[rng.uniform(-2,2,3) for _ in range(3)]
for label,P4 in [('rank3 V*',Pminus),('rank4 w-prime',Pminus+np.outer(wp,wp)),('rank4 w (S=-1)',Pminus+np.outer(w0,w0))]:
    Uf=lambda k: tickM(np.asarray(k,float),P4)
    rots={'V':set(),'T':set()}; qs=set(); epss=set(); nd=set()
    for R in hyperoct(3):
        for q in itertools.product([0,np.pi],repeat=3):
            for eps in (1,-1):
                for typ in ('V','T'):
                    N=twisted_null(Uf,R,np.array(q),eps,typ,ks,tol=1e-8)
                    if N:
                        rots[typ].add((tuple(R.ravel().astype(int)))); qs.add(q); epss.add(eps); nd.add(len(N))
    det=lambda t: round(np.linalg.det(np.array(t).reshape(3,3)))
    print(label,{t:(len(r),sorted(set(det(x) for x in r))) for t,r in rots.items()},'q',qs,'eps',epss,'nulldims',nd, flush=True)
    # 3-fold rotation present (cyclic perm of axes, det 1)?
    cyc=(0,1,0,0,0,1,1,0,0)
    print('  has cyclic axis permutation (type V):', any(np.array_equal(np.array(x).reshape(3,3)[[0,1,2]],np.array(x).reshape(3,3)) and False for x in rots['V']))
    P=[x for x in rots['V'] if np.array(x).reshape(3,3).trace()==0 and round(np.linalg.det(np.array(x).reshape(3,3)))==1 and all(abs(np.array(x).reshape(3,3)).sum(1)==1) and np.count_nonzero(np.diag(np.array(x).reshape(3,3)))==0]
    print('  rotations with no fixed axis (3-fold type) in V:',len(P))
