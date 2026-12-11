from lib70 import *
import random
out={}
Bm=np.load('<local-path>'); B0=np.load('<local-path>')
def make_eps(order):
    # order: list of positions; eps(ai,aj) = -1 if i==j; (-1)^(ai.aj) if pos(i)<pos(j); 1 if pos(i)>pos(j)
    pos={i:order.index(i) for i in range(8)}
    E=np.ones((8,8),int)
    for i in range(8):
        for j in range(8):
            if i==j: E[i,j]=-1
            elif pos[i]<pos[j]: E[i,j]=(-1)**(int(G[i,j]))
    def eps(a,b):
        s=0
        for i in range(8):
            if a[i]==0: continue
            for j in range(8):
                if b[j] and E[i,j]==-1: s+=a[i]*b[j]
        return -1 if s%2 else 1
    return eps
convs={'bourbaki 1..8':list(range(8)),'reversed':list(range(7,-1,-1)),'random perm':[3,0,6,1,7,2,5,4]}
# cocycle checks
rng=np.random.default_rng(7)
def cocycle_ok(eps):
    ok=True
    for _ in range(400):
        a,b,c=[roots[i] for i in rng.integers(0,240,3)]
        if eps(a,b)*eps(add(a,b),c)!=eps(b,c)*eps(a,add(b,c)) : ok=False
        if eps(a,b)*eps(b,a)!=(-1)**ip(a,b): ok=False
    return ok
def sing(M):
    s=np.linalg.svd(M.astype(float),compute_uv=False); return s
def sigspec(M,nd=6):
    s=np.round(np.sort(sing(M))[::-1],nd); c=Counter(s.tolist()); return {str(k):v for k,v in sorted(c.items(),reverse=True)}
def eigspec(M):
    w=np.linalg.eigvals(M.astype(float)); return Counter(np.round(np.abs(w.imag),6).tolist())
def signed(Bmask,eps,jsign=None):
    S=np.zeros((64,64))
    for i,e1 in enumerate(Mp):
        for j,e2 in enumerate(Mp):
            if Bmask[i,j]:
                h=add(e1,e2); s=eps(e1,e2)
                if jsign is not None: s*=jsign[h]
                S[i,j]=s
    return S
res={}
for nmc,order in convs.items():
    eps=make_eps(order); S=signed(Bm,eps); S0=signed(B0,eps)
    r={'cocycle_ok':cocycle_ok(eps),'S_antisymmetric':bool(np.allclose(S,-S.T)),'S0_antisymmetric':bool(np.allclose(S0,-S0.T)),
       'singular_values_S_(all 480 lines, all 60 roots with +1 gauge)':sigspec(S/15.0),'singular_values_S0':sigspec(S0/3.0),
       'S0_Pf_like: S0S0^T eigen':sigspec(S0@S0.T)}
    res[nmc]=r
    print(nmc,r)
out['conventions']=res
# gauge freedom of the sign of each joining root: random sign patterns on all 60 H roots
eps=make_eps(list(range(8)))
spec_sets=Counter(); 
for t in range(60):
    js={h:random.choice([-1,1]) for h in H}
    S=signed(Bm,eps,js); spec_sets[str(sigspec(S/15.0))]+=1
out['random_sign_gauges_of_the_60_joining_roots_(60 trials)_distinct_singular_spectra']=len(spec_sets)
print('distinct spectra among 60 random 60-root gauges:',len(spec_sets))
# vertex gauge invariance
S=signed(Bm,eps); d=np.diag(rng.choice([-1,1],64)); out['vertex_sign_gauge_changes_spectrum']=bool(not np.allclose(sing(d@S@d),sing(S)))
# neutral: enumerate all 2^12 sign patterns of the 12 neutral roots
Hn=sorted(set(h for h in H if CH.electric(h)==0 and tuple(CH.colour(h))==(0,0)))
assert len(Hn)==12
dist=Counter(); examples={}
for bits in itertools.product([1,-1],repeat=12):
    if bits[0]==-1: continue   # overall sign
    js=dict(zip(Hn,bits))
    S0=signed(B0,eps,js)
    # per copy-sector: A = 4x4 copy matrix; reduce: all 16 members behave alike? compute singular values of S0 (64)
    key=str(sigspec(S0/3.0,5)); dist[key]+=1; examples.setdefault(key,bits)
out['neutral_sign_patterns_2^11_distinct_singular_spectra_of_S0/3']={k:v for k,v in dist.items()}
print('neutral 2^11 patterns, distinct spectra:',len(dist))
for k,v in dist.items(): print(v,k)
# the copy-matrix: for the Dirac mate pair, entries eps for each of the 6 copy pairs & each h type. Build 4x4 antisym matrix per (member pair) 
def copy_matrix(eps,js,member_i):
    # S0 entries for member i (row) with its mate (col) across copies 
    M=np.zeros((4,4))
    S0=signed(B0,eps,js)
    j=int(np.nonzero(B0[member_i])[0][0])%16
    for c1 in range(4):
        for c2 in range(4):
            M[c1,c2]=S0[16*c1+member_i,16*c2+j]
    return M
js0={h:1 for h in Hn}
Cm={}
for i in range(16):
    M=copy_matrix(eps,js0,i); Cm[i]=M.tolist()
out['copy_matrices_with_gauge_+1_(entries_of_S0_from_member_i_to_its_mate)']={str(i):v for i,v in Cm.items()}
print('copy matrix member 0 mate:',np.array(Cm[0]),' sing',np.round(np.linalg.svd(np.array(Cm[0]))[1],4))
# are the copy matrices antisymmetric (member i to mate j) across i<->j? S0[(c1,i),(c2,j)]=-S0[(c2,j),(c1,i)] so M_ij(c1,c2) = - M_ji(c2,c1)
# node-6 selection: keep joining roots with node-6 U(1) charge -2/3 only (copies 0,1,2 pairs), or +2/3
for tag,val in (('-2/3',F(-2,3)),('+2/3',F(2,3))):
    selmask=np.zeros((64,64),int)
    for i,e1 in enumerate(Mp):
        for j,e2 in enumerate(Mp):
            if B0[i,j] and F(-1,3)*add(e1,e2)[5]==val: selmask[i,j]=1
    S0s=signed(selmask,eps,js0)
    out['node6_selection_'+tag]={'unsigned_B0_sel_spectrum(raw)':str(Counter(np.round(np.linalg.eigvalsh(selmask.astype(float)),6).tolist())),
       'unsigned_singular_normalised_by_3':sigspec(selmask/3.0),'signed_singular_normalised_by_3':sigspec(S0s/3.0),
       'n_zero_singular_values_signed':int((sing(S0s)<1e-9).sum()),'n_zero_unsigned':int((sing(selmask)<1e-9).sum())}
    print('node6',tag,out['node6_selection_'+tag])
# conference check: does S0 (gauge +1) have S0 S0^T = 3 * I ? 
S0=signed(B0,eps,js0); out['S0S0T_equals_3I_for_gauge+1']=bool(np.allclose(S0@S0.T,3*np.eye(64)))
print('S0 S0^T = 3 I (gauge +1):',out['S0S0T_equals_3I_for_gauge+1'])
json.dump(out,open('<local-path>','w'),indent=1,default=str)
np.save('<local-path>',S0)
