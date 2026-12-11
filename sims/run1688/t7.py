import sys; sys.path.insert(0,'<local-path>')
import numpy as np, itertools, json, collections
s5=np.sqrt(5)
eps=np.array([(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)])/2
S=np.zeros((5,4)); S[:4,:3]=eps; S[:4,3]=-1/(2*s5); S[4,3]=2/s5
def Smat(q): return 2.0/q*np.ones((q,q))-np.eye(q)
def U10(k,nu=0.0):
    q=10;n=5; L=np.vstack([S,-S]); sg=np.array([1]*5+[-1]*5); rev=(np.arange(q)+n)%q
    D=np.zeros((q,q),complex)
    for l in range(q): D[l,rev[l]]=np.exp(1j*(k@L[l]-nu*sg[l]))
    return D@Smat(q)
# S5 rep on links
perms=list(itertools.permutations(range(5)))
def Rl(g):
    M=np.zeros((10,10))
    for i in range(5):
        M[g[i],i]=1; M[5+g[i],5+i]=1
    return M
def chars(g):
    f=sum(1 for i in range(5) if g[i]==i)
    # 2-cycles
    c2=sum(1 for i in range(5) if g[i]!=i and g[g[i]]==i)//2
    chi2=f*(f-1)//2+c2
    return dict(c1=1,c4=f-1,c5=chi2-f)
dims={'c1':1,'c4':4,'c5':5}
def proj_weights(Psi):
    """Psi: 100-vector as 10x10 (pair of link labels); weights in irreps 1,4,5 of S5 acting on both labels"""
    w={'c1':0,'c4':0,'c5':0}
    Pm={k:np.zeros((100,100)) for k in w}
    for g in perms:
        R=np.kron(Rl(g),Rl(g)); ch=chars(g)
        for k in w: Pm[k]+=ch[k]*R
    out={}
    for k in w:
        P=dims[k]/120*Pm[k]; out[k]=float((Psi.conj()@P@Psi).real/(Psi.conj()@Psi).real)
    out['rest']=1-sum(out.values()); return out
res={}
rng=np.random.default_rng(3)
n3=np.array([1,2,3.]); n3/=np.linalg.norm(n3)
for K in [0.02,0.1,0.4]:
    q=np.r_[K*n3/2,0.0]
    U=U10(q); ev,V=np.linalg.eig(U); ph=np.angle(ev)
    w=np.arccos(np.mean(np.cos(S@q)))
    lab=[]
    for p in ph:
        z=np.exp(1j*p)
        lab.append('+w' if abs(z-np.exp(1j*w))<1e-8 else '-w' if abs(z-np.exp(-1j*w))<1e-8 else '0' if abs(z-1)<1e-8 else 'pi' if abs(z+1)<1e-8 else '?')
    cnt=collections.Counter(lab)
    mov=[i for i in range(10) if lab[i]=='+w'][0]; v=V[:,mov]/np.linalg.norm(V[:,mov])
    Psi=np.kron(v,v)
    pw=proj_weights(Psi)
    # single tick weights: moving state vector moment: weights in S5 irreps 1 and 4 (single link)
    # frozen x frozen (0 x 0): 16 states
    z0=[V[:,i] for i in range(10) if lab[i]=='0']
    Q,_=np.linalg.qr(np.array([np.kron(a,b) for a in z0 for b in z0]).T)
    # multiplicity of irreps in this class: tr(Q^dag P Q)/dim
    mult={}
    for k in dims:
        P=np.zeros((100,100))
        for g in perms:
            P+=chars(g)[k]*np.kron(Rl(g),Rl(g))
        P*=dims[k]/120
        mult[k]=float(np.trace(Q.conj().T@P@Q).real/dims[k])
    # mov x frozen (+w x 0)
    Q2,_=np.linalg.qr(np.array([np.kron(v,b) for b in z0]).T)
    mult2={}
    for k in dims:
        P=np.zeros((100,100))
        for g in perms: P+=chars(g)[k]*np.kron(Rl(g),Rl(g))
        P*=dims[k]/120; mult2[k]=float(np.trace(Q2.conj().T@P@Q2).real/dims[k])
    res['K=%g'%K]=dict(labels=dict(cnt),w=float(w),mov_x_mov_S5_weights=pw,frozen0_x_frozen0_irrep_multiplicity_weights=mult,mov_x_frozen0=mult2)
    print(K,dict(cnt),'mov x mov',{a:round(b,4) for a,b in pw.items()},'0x0',{a:round(b,3) for a,b in mult.items()},'mov x 0',{a:round(b,3) for a,b in mult2.items()})
# class counts of 100-dim pair tick
cnt=collections.Counter()
for a in [('+w',1),('-w',1),('0',4),('pi',4)]:
    pass
print('pair phase classes: (+w,+w)=1,(+-w,0/pi)=4+4 each sign..., 0x0=16, pi x pi=16, 0 x pi=32')
json.dump(res,open('res7.json','w'),indent=1)
