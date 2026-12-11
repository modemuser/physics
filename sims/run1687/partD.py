import numpy as np, itertools, json
from fractions import Fraction
np.set_printoptions(precision=5,suppress=True,linewidth=160)
res={}
# ---------- characters of S5 on 2-subsets, decomposition
def cycle_type(p):
    seen=set(); ct=[]
    for i in range(len(p)):
        if i in seen: continue
        j=i;l=0
        while j not in seen: seen.add(j); j=p[j]; l+=1
        ct.append(l)
    return tuple(sorted(ct,reverse=True))
classes=[(1,1,1,1,1),(2,1,1,1),(2,2,1),(3,1,1),(3,2),(4,1),(5,)]
sizes=[1,10,15,20,20,30,24]
irr={'1':[1,1,1,1,1,1,1],'sign':[1,-1,1,1,-1,-1,1],'4':[4,2,0,1,-1,0,-1],'4s':[4,-2,0,1,1,0,-1],
     '5':[5,1,1,-1,1,-1,0],'5s':[5,-1,1,-1,-1,1,0],'6':[6,0,-2,0,0,0,1]}
perms=list(itertools.permutations(range(5)))
def char_pairs(p):
    return sum(1 for (i,j) in itertools.combinations(range(5),2) if {p[i],p[j]}=={i,j})
def char_perm(p): return sum(1 for i in range(5) if p[i]==i)
def decomp(chi):
    # chi: dict class->value
    out={}
    for name,v in irr.items():
        m=sum(sizes[c]*chi[c]*v[c] for c in range(7))/120
        if abs(m)>1e-9: out[name]=m
    return out
chi_pairs={}; chi_perm={}
for p in perms:
    c=classes.index(cycle_type(p)); chi_pairs[c]=char_pairs(p); chi_perm[c]=char_perm(p)
print('chi pairs',[chi_pairs[c] for c in range(7)]); print('S5 decomposition of the 10 pairs:',decomp(chi_pairs))
res['pairs_S5']=decomp(chi_pairs)
# link space 10 links (fwd+back) = 2 x perm
chi_links={c:2*chi_perm[c] for c in range(7)}; print('S5 decomposition of 10 links:',decomp(chi_links)); res['links_S5']=decomp(chi_links)
# Sym^2 of standard 4 and of perm
chi_std={c:chi_perm[c]-1 for c in range(7)}
chi_sym2={}
for p in perms:
    pass
def sym2_char(chi):
    # chi(g^2) needed
    out={}
    for p in perms:
        c=classes.index(cycle_type(p)); p2=tuple(p[p[i]] for i in range(5)); c2=classes.index(cycle_type(p2))
        out[c]=(chi[c]**2+chi[c2])/2
    return out
cs=sym2_char(chi_std); print('Sym^2 of standard 4 =',decomp(cs))
res['sym2_std']=decomp(cs)
# ---------- restriction to S4 (fixing element 4)
S4=[p for p in perms if p[4]==4]
cl4=[(1,1,1,1),(2,1,1),(2,2),(3,1),(4,)]; sz4=[1,6,3,8,6]
irr4={'A1':[1,1,1,1,1],'A2':[1,-1,1,1,-1],'E':[2,0,2,-1,0],'T1':[3,-1,-1,0,1],'T2':[3,1,-1,0,-1]}
def ct4(p): return tuple(sorted(cycle_type(p[:4]),reverse=True))
def dec4(fun):
    chi=[0]*5
    for p in S4: chi[cl4.index(ct4(p))]=fun(p)
    return {n:sum(sz4[c]*chi[c]*v[c] for c in range(5))/24 for n,v in irr4.items() if abs(sum(sz4[c]*chi[c]*v[c] for c in range(5))/24)>1e-9}
print('S4 content of 10 pairs',dec4(char_pairs))
print('S4 content of Sym2std chars (the 10 = 1+4+5 pieces):')
# 5-dim irrep character on S4 elements: from irr '5' by class in S5 of p
def chi_irr(name): return lambda p: irr[name][classes.index(cycle_type(p))]
for nm in ('1','4','5'): print('  irrep',nm,'restricted to S4:',dec4(chi_irr(nm)))
res['S4_of']={nm:dec4(chi_irr(nm)) for nm in ('1','4','5')}
print('S4 content of 10 links:',dec4(lambda p:2*char_perm(p)))
# frozen / moving at k=0 : explicit eigenspaces and S5 characters
S=np.zeros((5,4)); s5=np.sqrt(5)
eps=np.array([(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)])/2
S[:4,:3]=eps; S[:4,3]=-1/(2*s5); S[4,3]=2/s5
def U10(k,nu):
    n=5;q=10;L=np.vstack([S,-S]); sg=np.array([1]*5+[-1]*5); rev=(np.arange(q)+n)%q
    D=np.zeros((q,q),complex)
    for l in range(q): D[l,rev[l]]=np.exp(1j*(k@L[l]-nu*sg[l]))
    return D@(0.2*np.ones((q,q))-np.eye(q))
def permrep(p):
    P=np.zeros((10,10))
    for i in range(5): P[p[i],i]=1; P[5+p[i],5+i]=1
    return P
U0=U10(np.zeros(4),0.0)
print('S5-equivariance of U(0): ',max(np.abs(permrep(p)@U0-U0@permrep(p)).max() for p in perms[:30]))
ev,evec=np.linalg.eig(U0)
for lam in (1,-1):
    sel=np.abs(ev-lam)<1e-9; Vs=evec[:,sel]; Q,_=np.linalg.qr(Vs)
    chi={}
    for p in perms:
        c=classes.index(cycle_type(p)); chi[c]=np.trace(Q.conj().T@permrep(p)@Q).real
    print('U(0) eigenvalue',lam,'dim',Q.shape[1],' S5 content',decomp(chi))
    res['k0_eig%d'%lam]={'dim':int(Q.shape[1]),'S5':decomp(chi)}
# moving band at k=0 is the trivial pair; frozen: eigenvalue +1 minus 2 trivial and -1
# ---------- moments of single hops
def sym_tr(v):
    M=np.outer(v,v); return M
print('--- per-link quadrupoles (4D s s^T, traceless part), split in the (x3;y) frame')
E_basis=[np.diag([1,-1,0])/np.sqrt(2),np.diag([-1,-1,2])/np.sqrt(6)]
for i in range(5):
    s=S[i]; x=s[:3]; y=s[3]
    T3=np.outer(x,x)-np.trace(np.outer(x,x))/3*np.eye(3)
    e=[np.sum(T3*B) for B in E_basis]; t2=[T3[0,1],T3[0,2],T3[1,2]]
    scal=(x@x)/3-y**2   # stretch between 3-space and y
    print('link',i+1,' E comps (xx-yy, 2zz-xx-yy):',np.round(e,6),' T2 comps (xy,xz,yz):',np.round(t2,4),' vector part x*y:',np.round(x*y,4),' scalar |x|^2/3-y^2:',round(scal,5))
    res.setdefault('moments',[]).append({'E':[float(v) for v in e],'T2':[float(v) for v in t2],'vec':[float(v) for v in x*y],'scal':float(scal)})
print('sum over links of traceless 4D quadrupole (isotropy):',np.abs(sum(np.outer(S[i],S[i]) for i in range(5))-np.eye(4)).max())
# E-moment of all ten directions summed with weights (stay link weight): zero
tot=np.zeros(2)
for i in range(5):
    x=S[i][:3]; T3=np.outer(x,x)-(x@x)/3*np.eye(3); tot+=np.array([np.sum(T3*B) for B in E_basis])
print('sum E moment',tot)
# pair-count (bilinear) quadrupole: products s_i s_j of different links: E content?
print('--- off-diagonal products x_i x_j (i!=j), 3D traceless part, E content:')
mx=0
for i,j in itertools.combinations(range(5),2):
    x=S[i][:3];z=S[j][:3]; M=(np.outer(x,z)+np.outer(z,x))/2; M=M-np.trace(M)/3*np.eye(3)
    e=[np.sum(M*B) for B in E_basis]; mx=max(mx,np.abs(e).max())
    print((i+1,j+1),np.round(e,4))
res['maxE_offdiag']=float(mx)
json.dump(res,open('<local-path>','w'),indent=1,default=str)
