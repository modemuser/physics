import numpy as np, itertools, json
from sympy.combinatorics import Permutation
eps=np.array([(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)],float); s=eps/2
v=np.vstack([s,-s]); q=8; rev=np.array([(l+4)%8 for l in range(8)])
S=2*np.ones((q,q))/q-np.eye(q)
def U(k):
    M=np.zeros((q,q),complex)
    for l in range(q): M[rev[l],:]=np.exp(-1j*np.dot(k,v[l]))*S[l,:]
    return M
perms=list(itertools.permutations(range(4)))
def cname(p):
    c=dict(Permutation(list(p)).cycle_structure)
    if c.get(1)==4: return 'e'
    if c.get(3)==1: return 'C3'
    if c.get(2)==2: return 'C2'
    if c.get(4)==1: return 'S4'
    return 'sd'
table={'A1':{'e':1,'C3':1,'C2':1,'S4':1,'sd':1},'A2':{'e':1,'C3':1,'C2':1,'S4':-1,'sd':-1},'E':{'e':2,'C3':-1,'C2':2,'S4':0,'sd':0},'T1':{'e':3,'C3':0,'C2':-1,'S4':1,'sd':-1},'T2':{'e':3,'C3':0,'C2':-1,'S4':-1,'sd':1}}
def rep8(p):
    R=np.zeros((8,8))
    for i in range(4): R[p[i],i]=1; R[4+p[i],4+i]=1
    return R
def decomp(P):  # P projector commuting with T_d, character tr(P R_g)
    out={}
    for n,t in table.items():
        out[n]=round(float(sum(t[cname(p)]*np.trace(P@rep8(p)) for p in perms).real/24),4)
    return {k:x for k,x in out.items() if abs(x)>1e-6}
res={}
# k small generic and along axes; frozen projector = eigenvalue +-1 eigenspaces (generic k: 3+3), moving = rest
def frozen_proj(k):
    w,V=np.linalg.eig(U(k)); Vi=np.linalg.inv(V)
    sel=[i for i in range(8) if abs(w[i]-1)<1e-7 or abs(w[i]+1)<1e-7]
    return (V[:,sel]@Vi[sel,:]), len(sel), w
for name,kd in [('k->0 along (1,2,3)',(1,2,3)),('k->0 along (0,0,1)',(0,0,1)),('k->0 along (1,1,1)',(1,1,1)),('k->0 along (1,1,0)',(1,1,0))]:
    k=1e-3*np.array(kd,float)/np.linalg.norm(kd)
    Pf,n,w=frozen_proj(k)
    # for non-generic directions T_d is broken to little group at k != 0 : report tr over the full T_d anyway of the k->0 limit projector (valid if projector continuous): check commutation
    comm=max(np.linalg.norm(Pf@rep8(p)-rep8(p)@Pf) for p in perms)
    res[name]={'n_frozen':n,'commutes_with_Td':float(comm),'decomp_frozen':decomp(Pf) if comm<1e-3 else 'direction dependent','decomp_moving':decomp(np.eye(8)-Pf) if comm<1e-3 else 'direction dependent','moving_eigs':[complex(x) for x in np.round(w[np.abs(np.abs(w)-1)<1e-9],3) if abs(x.imag)>1e-6][:2]}
    print(name,res[name])
# exact k=0: eigenvalues
w0,V0=np.linalg.eig(U(np.zeros(3))); print('k=0 eigenvalues',np.round(w0,4))
res['k0_eigs']=[str(np.round(x,4)) for x in w0]
for lam in (1,-1,None):
    pass
# eigenspace of U(0) at +1 and -1, and the rest, with T_d content
def eigproj(lam):
    P=np.zeros((8,8),complex); w,V=np.linalg.eig(U(np.zeros(3))); Vi=np.linalg.inv(V)
    sel=[i for i in range(8) if abs(w[i]-lam)<1e-8]
    return V[:,sel]@Vi[sel,:],len(sel)
for lam in (1,-1):
    P,n=eigproj(lam); res['k0_eigenspace_%+d'%lam]={'dim':n,'Td':decomp(P)}; print('k=0 eigenspace',lam,n,decomp(P))
# S ~ as a 4x4 Gram: S4 = J/2 - 1 = - (I - J/2): flat Gram of the continuum cone
G4=np.eye(4)-0.5*np.ones((4,4)); S4=0.5*np.ones((4,4))-np.eye(4)
res['S4_equals_minus_Gram_c_half']=bool(np.allclose(S4,-G4)); res['Gram_c_half_squared_is_identity']=bool(np.allclose(G4@G4,np.eye(4)))
print('S4=-G(c=1/2)?',res['S4_equals_minus_Gram_c_half'],'G^2=1',res['Gram_c_half_squared_is_identity'])
# Gram of (1;s_i) in metric diag(-kappa,1,1,1)
for kap in (0.75,0.25):
    G=-kap+s@s.T; print('kappa',kap,'Gram diag',np.round(np.diag(G),3),'off',round(G[0,1],3),'eig',np.round(np.linalg.eigvalsh(G),3))
# dispersion check: moving bands cos w = cos a cos b cos c
k=np.array([0.7,0.3,-0.5]); w=np.linalg.eigvals(U(k)); mov=[x for x in w if abs(x.imag)>1e-6 and abs(abs(x)-1)<1e-9]
a,b,c=k/2; print('moving',np.angle(mov),'arccos',np.arccos(np.cos(a)*np.cos(b)*np.cos(c)))
json.dump(res,open('<local-path>','w'),indent=1,default=str)
