"""run1674 part b: the Lie lift of P (Frenkel-Kac signs), P-invariant vacuum, Yukawa block and its circulant structure."""
import sys, json
sys.path.insert(0,'<local-path>'); sys.path.insert(0,'<local-path>')
import numpy as np
from lib70 import *
from tower import e8
OUT={}
R=roots; IDX={r:i for i,r in enumerate(R)}
f=np.zeros((8,8),int)
for i in range(8):
    for j in range(8):
        f[i,j]= 1 if i==j else (int(G[i,j])%2 if i<j else 0)
def epsbit(a,b):   # bit of eps(a,b)
    return int(np.array(a)@f@np.array(b))%2
def P24(v):
    for j in [0,1,2,3,4,6,7]: v=e8.mirror_node(j,v)
    return v
def P(v):
    for _ in range(8): v=P24(v)
    return v
PI={r:P(r) for r in R}
# cocycle sanity: eps(a,b)eps(b,a)=(-1)^(a.b) and eps(a,a)=(-1)^{(a,a)/2}
assert all(epsbit(a,b)^epsbit(b,a)==ip(a,b)%2 for a in R[:40] for b in R[:40])
assert all(epsbit(a,a)==1 for a in R)
# GF(2) system for eta (one bit per root)
rows=[]
for a in R:
    for b in R:
        s=add(a,b)
        if s in isroot and IDX[a]<IDX[b]:
            m=(1<<IDX[a])|(1<<IDX[b])|(1<<IDX[s]) if False else 0
            m=0
            for t in (a,b,s): m^=(1<<IDX[t])
            rhs=epsbit(PI[a],PI[b])^epsbit(a,b)
            rows.append((m,rhs))
for a in R:
    na=neg(a)
    if IDX[a]<IDX[na]: rows.append(((1<<IDX[a])^(1<<IDX[na]),0))
def solve(rows,n):
    piv={}
    for m,r in rows:
        while m:
            h=m.bit_length()-1
            if h in piv:
                pm,pr=piv[h]; m^=pm; r^=pr
            else:
                piv[h]=(m,r); break
        else:
            if r: return None
    # back substitution, free vars = 0
    x=[0]*n
    for h in sorted(piv):
        m,r=piv[h]
        v=r
        mm=m^(1<<h)
        while mm:
            b=mm.bit_length()-1; v^=x[b]; mm^=(1<<b)
        x[h]=v
    return x,len(piv)
sol=solve(rows,240)
assert sol is not None, "no lift"
eta,rank=sol; OUT['gf2_rank']=rank; OUT['gf2_free']=240-rank; OUT['n_equations']=len(rows)
eta=dict(zip(R,eta))
# order of the lift
def s3(a): return eta[a]^eta[PI[a]]^eta[PI[PI[a]]]
OUT['lift_cube_is_identity_on_roots']=all(s3(a)==0 for a in R)
OUT['lift_cube_sign_counts']=dict(Counter(s3(a) for a in R))
etap={a:(eta[a]^s3(a)) for a in R}      # phi^4 = lift of P of order 3
assert all(etap[a]^etap[PI[a]]^etap[PI[PI[a]]]==0 for a in R)
# check etap also solves the lift equations
bad=sum(1 for a in R for b in R if add(a,b) in isroot and (etap[a]^etap[b]^etap[add(a,b)])!=(epsbit(PI[a],PI[b])^epsbit(a,b)))
OUT['phi4_lift_equation_violations']=bad
OUT['eta_even_in_a']=all(etap[a]==etap[neg(a)] for a in R)
# states: M+ (64) index Midx; Q = signed perm
n=64
Q=np.zeros((n,n),int)
for r in Mp: Q[Midx[P(r)],Midx[r]]=1-2*etap[r]
assert (Q@Q@Q==np.eye(n,dtype=int)).all()
OUT['Q_cubed_identity']=True
OUT['Q_signs_on_copy4']=sorted(set(int(Q[i,i]) for i in range(48,64)))
# vacuum: neutral colourless (10,6) roots with node-6 coefficient +2 (copies 1-3 pairs)
NC=[r for r in H if CH.electric(r)==0 and tuple(CH.colour(r))==(0,0) and r[5]==2]
orbs=[]; seenr=set()
for r in NC:
    if r in seenr: continue
    o=[r,PI[r],PI[PI[r]]]; seenr|=set(o); orbs.append(o)
OUT['vacuum_orbits']=len(orbs)
def vacuum(vs):   # vs: one value per orbit; P-invariant: v_{P h} = eta'(h) v_h
    v={}
    for o,val in zip(orbs,vs):
        v[o[0]]=val; v[o[1]]=(1-2*etap[o[0]])*val; v[o[2]]=(1-2*etap[o[1]])*v[o[1]]
        assert (1-2*etap[o[2]])*v[o[2]]==val
    return v
def Ymat(v):
    Y=np.zeros((n,n))
    for h,val in v.items():
        for e2 in Mp:
            e1=tuple(a-b for a,b in zip(h,e2))
            if e1 in Midx:
                Y[Midx[e1],Midx[e2]]+=val*(1-2*epsbit(h,e2))
    return Y
def report(vs,tag):
    v=vacuum(vs); Y=Ymat(v)
    res={}
    res['antisym']=bool(np.allclose(Y,-Y.T))
    res['covariant_QYQT=Y']=bool(np.allclose(Q@Y@Q.T,Y))
    sv=np.linalg.svd(Y,compute_uv=False)
    res['singular_values_counts']=dict(Counter(round(float(s),6) for s in sv))
    # per-member circulant blocks in the shift gauge
    # gauge: f_{m,c}: choose basis of copies 1..3 for member m: f_{m,1}=unit(copy0,m), f_{m,2}=Q f_{m,1}, f_{m,3}=Q f_{m,2}
    def basis(m):
        e=np.zeros(n); e[16*0+m]=1  # copy index 0 (copy 1)
        return [e,Q@e,Q@Q@e]
    blocks={}
    for m in range(16):
        Bm=basis(m)
        for m2 in range(16):
            Bn=basis(m2)
            blk=np.array([[Bm[c]@Y@Bn[c2] for c2 in range(3)] for c in range(3)])
            if np.abs(blk).max()>1e-9: blocks[(m,m2)]=blk
    res['n_nonzero_member_blocks']=len(blocks)
    circ=True; ys=set()
    for (m,m2),blk in blocks.items():
        for c in range(3):
            for c2 in range(3):
                if abs(blk[c,c2]-blk[(c+1)%3,(c2+1)%3])>1e-9: circ=False
        ys.add(tuple(round(float(blk[0,(k)%3]),6) for k in range(3)))
    res['blocks_circulant']=circ
    res['first_rows_(y0,y1,y2)_distinct']=sorted(ys)
    # fourier moduli of each block
    w=np.exp(2j*np.pi/3)
    mods=set()
    for blk in blocks.values():
        row=blk[0]
        lam=[abs(sum(row[k]*w**(k*nn) for k in range(3))) for nn in range(3)]
        mods.add(tuple(round(l,6) for l in lam))
    res['fourier_moduli_of_blocks']=sorted(mods)
    return res
OUT['invariant_vacuum_A=1,B=0']=report([1.0,0.0],'A')
OUT['invariant_vacuum_A=0,B=1']=report([0.0,1.0],'B')
OUT['invariant_vacuum_A=1,B=1']=report([1.0,1.0],'AB')
OUT['invariant_vacuum_A=1,B=-1']=report([1.0,-1.0],'AB-')
OUT['invariant_vacuum_A=1,B=0.5']=report([1.0,0.5],'AB.5')
# non invariant vacuum: random single root
v1={NC[0]:1.0}; Y1=Ymat(v1); OUT['single_root_vacuum']={'antisym':bool(np.allclose(Y1,-Y1.T)),'covariant':bool(np.allclose(Q@Y1@Q.T,Y1)),'sv':dict(Counter(round(float(s),6) for s in np.linalg.svd(Y1,compute_uv=False)))}
# diagonal (same-copy) part: any Higgs root couples copy a to copy a?  entries Y[e1,e2] with copy(e1)==copy(e2)
Yall=np.zeros((n,n))
for h in H:
    for e2 in Mp:
        e1=tuple(a-b for a,b in zip(h,e2))
        if e1 in Midx and copy_of[e1]==copy_of[e2]: Yall[Midx[e1],Midx[e2]]=1
OUT['same_copy_couplings_through_any_of_the_60']=int(Yall.sum())
# pair structure: which members does member m pair with (P16)?
v=vacuum([1.0,0.0]); Y=Ymat(v)
pairs=Counter()
for i in range(n):
    for j in range(n):
        if abs(Y[i,j])>0: pairs[(stdname(Mp[i]),stdname(Mp[j]))]+=1
OUT['member_pairs_in_vacuum_A']=[f"{a}-{b}:{c}" for (a,b),c in sorted(pairs.items())]
# fourth copy coupling to the three under P-invariance: uniform star (use all 6 NC with node6 -2 -> copy 4 pairs)
NC4=[r for r in H if CH.electric(r)==0 and tuple(CH.colour(r))==(0,0) and r[5]==-2]
orbs4=[]; s4=set()
for r in NC4:
    if r in s4: continue
    o=[r,PI[r],PI[PI[r]]]; s4|=set(o); orbs4.append(o)
def vac4(vs):
    v={}
    for o,val in zip(orbs4,vs):
        v[o[0]]=val; v[o[1]]=(1-2*etap[o[0]])*val; v[o[2]]=(1-2*etap[o[1]])*v[o[1]]
    return v
Y4=Ymat(vac4([1.0,0.0]))
OUT['node6_minus2_vacuum_(copy4_star)']={'antisym':bool(np.allclose(Y4,-Y4.T)),'covariant':bool(np.allclose(Q@Y4@Q.T,Y4)),'sv':dict(Counter(round(float(s),6) for s in np.linalg.svd(Y4,compute_uv=False)))}
# mixed: all four orbits at once (both signs of node 6), uniform 1 on each
Ymix=Ymat(vacuum([1.0,0.0]))*1.0+Y4*0.7
svm=np.linalg.svd(Ymix,compute_uv=False)
OUT['three_plus_one_vacuum_c=1,d=0.7']={'covariant':bool(np.allclose(Q@Ymix@Q.T,Ymix)),'sv':dict(Counter(round(float(s),6) for s in svm))}
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
for k,v in OUT.items(): print(k,':',v)
