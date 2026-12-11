from lib import *
from partAB import pocket, split
from collections import Counter
import json, math
SM = standard_model.build(); COPY=SM["COPY"]; LAB=standard_model.LAB
R8=e8.ROOTS
OUT={}
x=sp.symbols('x')
# --- plane norms done right
def planes_of(Tm,G,h):
    ang=[a for a in range(1,h) if math.gcd(a,h)==1 and a<=h//2]   # a/h *2pi : primitive; planes for a and complement
    res=[]
    for a in ang:
        c=2*math.cos(2*math.pi*a/h)
        M=sp.Matrix(np.array((Tm*Tm).tolist(),dtype=float)-c*np.array(Tm.tolist(),dtype=float)+np.eye(4))
        Mn=np.array(M.tolist(),dtype=float)
        u,s,vt=np.linalg.svd(Mn)
        W=vt[s<1e-9].T  # kernel basis 4 x 2
        Gn=np.array(G.tolist(),dtype=float)
        Pi=W@np.linalg.inv(W.T@Gn@W)@W.T@Gn
        res.append((a,Pi))
    return res
tab={}
for N,h in [(9,5),(13,8)]:
    C,Fm,Gm,T,K=pocket(N,h); Bm=sp.Matrix(K).T; G=Bm.T*C*Bm; Gn=np.array(G.tolist(),dtype=float)
    Tm=(Bm.T*Bm).inv()*Bm.T*(T*Bm)
    pl=planes_of(Tm,G,h)
    for a,Pi in pl: assert np.allclose(Pi@Pi,Pi,atol=1e-8)
    Ginv=G.inv()
    out={}
    allp=[]
    for r in R8:
        v=sp.Matrix(list(r)+[0]*(N-8)); p=Bm.T*C*v
        cc=np.array([float(t) for t in (Ginv*p)])
        nn=[float(cc@Pi.T@Gn@Pi@cc) for a,Pi in pl]
        allp.append((r,nn))
    # distinct plane-norm pairs over all 240 and over matter
    cnt=Counter(tuple(round(t,5) for t in nn) for r,nn in allp)
    out['distinct_plane_norm_pairs_all240']={str(k):v for k,v in sorted(cnt.items())}
    mm=Counter(tuple(round(t,5) for t in nn) for r,nn in allp if COPY.get(r) in LAB)
    out['plane_norms_matter64']={str(k):v for k,v in sorted(mm.items())}
    # shortest vectors plane norms
    sv=short_vectors(G,4)
    pn=set()
    for c in sv[4]:
        cc=np.array(c,dtype=float); pn.add(tuple(round(float(cc@Pi.T@Gn@Pi@cc),5) for a,Pi in pl))
    out['shortest_plane_norms']=sorted(pn)
    # ratios of plane radii
    rad=sorted(set(round(math.sqrt(t),5) for r,nn in allp for t in nn if t>1e-9))
    out['radii']=rad
    # Toda masses
    out['planes_h_a']=[a for a,_ in pl]
    tab[f"E{N}"]=out
    print("=====",N,h)
    for k,v in out.items(): print(k,v)
# Toda masses
c=math.cos; pi=math.pi
toda=[1,2*c(pi/5),2*c(pi/30),4*c(pi/5)*c(7*pi/30),4*c(pi/5)*c(2*pi/15),4*c(pi/5)*c(pi/30),8*c(pi/5)**2*c(7*pi/30),8*c(pi/5)**2*c(2*pi/15)]
print("Toda m_a/m_1:",[round(t,5) for t in toda])
OUT['toda']=toda
# check: Perron-Frobenius eigvec of E8 Cartan gives same
Cn=np.array(e8.CARTAN,dtype=float); w,v=np.linalg.eigh(Cn); pf=np.abs(v[:,0]); pf=pf/pf.min()
print("PF eigenvector (E8 Cartan lowest) / min:",sorted(np.round(pf,5)))
OUT['pf']=sorted(np.round(pf,5).tolist())
# ratios in pocket of E9 matching Toda?
rad=tab['E9']['radii']
hits=[]
for i,a in enumerate(toda):
    for r1 in rad:
        for r2 in rad:
            if r2>0 and abs(r1/r2-a)<1e-3 and a>1.01: hits.append((i+1,round(a,4),r1,r2))
print("toda ratio hits among E9 plane radii ratios:",hits[:10])
OUT['E9_toda_hits']=hits
OUT['planes']=tab
json.dump(OUT,open('partF.json','w'),default=str)
