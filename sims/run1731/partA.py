from obj import *
import json
from fractions import Fraction as Fr
VP=json.load(open('<local-path>'))
VP={int(k):int(v) for k,v in VP.items()}
Cs=sp.Matrix(C8)
def pdet_E8(vecs):
    """E8-form Vp of vectors (list of 8-vectors): det(C N) if rank 8 else pdet via charpoly"""
    if not vecs: return 0
    M=sp.Matrix(vecs)  # k x 8
    N=M.T*M
    if N.rank()<8:
        x=sp.symbols('x'); cp=sp.Poly((Cs*N).charpoly(x).as_expr(),x).all_coeffs()[::-1]
        for i,a in enumerate(cp):
            if a!=0: return int(a*(-1)**(8-i))
        return 0
    return int((Cs*N).det())
def pdet_form(vecs,form):
    M=sp.Matrix(vecs); Gm=M*form*M.T
    if Gm.rank()==Gm.shape[0]: return int(Gm.det()),'full'
    x=sp.symbols('x'); cp=sp.Poly(Gm.charpoly(x).as_expr(),x).all_coeffs()[::-1]
    for i,a in enumerate(cp):
        if a!=0: return int(a*(-1)**(Gm.shape[0]-i)),'pdet(rank %d)'%Gm.rank()
    return 0,'zero'
rows=[]
for N in range(9,41):
    d=build(N); q=N-8; CN=d['CN']
    detG=int(d['G'].det()); rk=d['G'].rank()
    isIJ=(d['G']==sp.eye(q)-sp.ones(q,q))
    # E8 parts of n_i
    E8n=[list(decompose(list(n),N)[0]) for n in d['ns']]
    zero_n=all(all(x==0 for x in e) for e in E8n)
    # E8 parts of T n_i
    En=[list(e) for e in d['En']]
    distinct=len({tuple(e) for e in En if any(e)})
    rankEn=sp.Matrix(En).rank()
    vEn=pdet_E8(En)
    # lattice: basis matrix [E8 simple roots; n_i] determinant
    B=sp.zeros(N,N)
    for i in range(8): B[i,i]=1
    for i,n in enumerate(d['ns']):
        for j in range(N): B[8+i,j]=n[j]
    detB=int(B.det())
    # orbit T^j n_1, j=0..q-1
    T=d['T']; orb=[d['ns'][0]]
    for _ in range(q-1): orb.append(T*orb[-1])
    E8o=[list(decompose(list(m),N)[0]) for m in orb]
    vo=pdet_E8(E8o)
    gram_o,kind=pdet_form([list(m) for m in orb],CN)
    nz=sum(1 for e in E8o if any(e))
    rows.append(dict(N=N,q=q,detG=detG,rankG=rk,isIJ=bool(isIJ),zero_E8_of_n=zero_n,distinct_En=distinct,rank_En=int(rankEn),Vp_En=vEn,detB=detB,Vp_orbit_E8parts=vo,gram_orbit=gram_o,gram_kind=kind,nonzero_E8parts=nz,Vp_q=VP.get(q,0)))
    print(rows[-1],flush=True)
json.dump(rows,open('partA.json','w'))
