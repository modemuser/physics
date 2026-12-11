from libA import *
import json, sys
KV10 = np.array([np.kron(a,a) for a in V10])          # not used directly
def tens(u,v): return (np.outer(u,v)+np.outer(v,u)).ravel()
# ---------- builders: return (Ufun(K4)->matrix, Tmap (nstate x 16), name)
def pairsA(Gname):
    n=10
    P=np.zeros((10,10))   # projector onto link-sum space (1+4) : span u_i
    Um=np.zeros((10,5))
    for p,(i,j) in enumerate(PAIRS): Um[p,i]=1; Um[p,j]=1
    Q,_=np.linalg.qr(Um); P14=Q@Q.T; P5=np.eye(10)-P14
    G={'1-2P(1+4)':np.eye(10)-2*P14,'1-2P(5)':np.eye(10)-2*P5,'(2/10)J-1':0.2*np.ones((10,10))-np.eye(10)}[Gname]
    hop=np.array([S[i]+S[j] for i,j in PAIRS])
    Tm=np.array([tens(S[i],S[j]) for i,j in PAIRS])
    return (lambda K: np.diag(np.exp(1j*hop@np.asarray(K)))@G), Tm, 'A:10 pairs, '+Gname
def pairsB(Gname):
    # 20 states (pair, sigma); Rev swaps sigma
    labs=[(p,sg) for sg in (1,-1) for p in range(10)]
    hop=np.array([sg*(S[PAIRS[p][0]]+S[PAIRS[p][1]]) for p,sg in labs])
    Tm=np.array([tens(sg*S[PAIRS[p][0]],sg*S[PAIRS[p][1]]) for p,sg in labs])
    Rev=np.kron(np.array([[0,1],[1,0]]),np.eye(10))
    if Gname=='(2/20)J-1': G=0.1*np.ones((20,20))-np.eye(20)
    else: # reflection about the link sums (both orientations): w_i = sum over pairs containing i, both sigma
        W=np.zeros((20,5))
        for a,(p,sg) in enumerate(labs):
            i,j=PAIRS[p]; W[a,i]=1; W[a,j]=1
        Q,_=np.linalg.qr(W); G=np.eye(20)-2*Q@Q.T
    return (lambda K: Rev@np.diag(np.exp(1j*hop@np.asarray(K)))@G), Tm, 'B:20 (pair,sigma), Rev, '+Gname
def sym2():
    B=[]
    for i in range(10):
        for j in range(i,10):
            v=np.zeros(100)
            if i==j: v[i*10+i]=1
            else: v[i*10+j]=v[j*10+i]=1/np.sqrt(2)
            B.append(v)
    B=np.array(B).T   # 100x55
    KV=np.array([np.outer(a,b).ravel() for a in V10 for b in V10])  # 100x16
    Tm=B.T@KV
    return (lambda K: B.T@np.kron(U1(np.asarray(K)/2),U1(np.asarray(K)/2))@B), Tm, 'C:Sym^2(10) at K/2 each (equal sharing put in)', B
def analyse(Uf,Tm,name,K,n3,kvec_fn,verbose=True):
    """K magnitude; direction n (4-vector, 3D part = helicity axis)"""
    out=[]
    Kv=kvec_fn(K)
    M=Uf(Kv); ev,V=np.linalg.eig(M)
    # orthonormalise degenerate clusters via Schur
    from scipy.linalg import schur
    T_,Z=schur(M,output='complex'); ev=np.diag(T_); V=Z
    ph=np.angle(ev)
    # shift near pi: treat phase and phase-pi both
    groups=cluster(ph,2e-3*K)
    for g in groups:
        p=float(np.mean(ph[g])); 
        near_pi = abs(abs(p)-np.pi)<0.5
        pp = p-np.sign(p)*np.pi if near_pi else p
        Ts=[(Z[:,a]@Tm) if Tm is not None else np.zeros(16) for a in g]
        r,jev,res=helicity_cluster(Ts,n3)
        hw,tn=helicity_weights(Ts,n3)
        out.append(dict(pi=bool(near_pi),speed=pp/(K*C),dim=len(g),tensor_rank=r,hw=np.round(hw,3).tolist(),tnorm=float(tn)))
    return out
def show(out,title):
    print('  ',title)
    for o in sorted(out,key=lambda o:(o['pi'],o['speed'])):
        print('     %s v/c=%8.4f dim %2d trank %2d  w(m=-2..2)=%s |T|^2=%.3f'%('pi+' if o['pi'] else '   ',o['speed'],o['dim'],o['tensor_rank'],o['hw'],o['tnorm']))
if __name__=='__main__':
    K=float(sys.argv[1]) if len(sys.argv)>1 else 0.02
    dirs={'z':np.array([0,0,1,0.]),'111':np.array([1,1,1,0.])/3**.5,'y(hidden)':np.array([0,0,0,1.]),'gen4':np.array([.3,-.5,.7,.4])/np.linalg.norm([.3,-.5,.7,.4])}
    builders=[pairsA('1-2P(1+4)'),pairsA('1-2P(5)'),pairsA('(2/10)J-1'),pairsB('link-sum reflection'),pairsB('(2/20)J-1'),sym2()[:3]]
    res={}
    for Uf,Tm,name in builders:
        print('==',name,' K=',K)
        for dn,d in dirs.items():
            n3=d[:3] if np.linalg.norm(d[:3])>0.5 else np.array([0,0,1.])
            out=analyse(Uf,Tm,name,K,n3,lambda K,d=d:K*d)
            show(out,'direction '+dn+(' (helicity axis = 3D part)' if dn!='y(hidden)' else ' (helicity axis z by convention)'))
            res[name+'|'+dn]=out
    json.dump(res,open('<local-path>'%K,'w'),indent=0)
