import sys; sys.path.insert(0,'<local-path>'); sys.path.insert(0,'<local-path>')
import numpy as np, json
from lib70 import *
import lib2
from lib2 import VL,VR,T1,T2,U0,nrm
from lib54 import nullspace
out={}
P='<local-path>'
Bm=np.load(P+'B.npy').astype(float); B0=np.load(P+'B0.npy').astype(float); S0=np.load(P+'S0.npy')
# signed version of the full B (cocycle conv 1, all roots +1)
import importlib.util
src=open(P+'b.py').read()
# reuse make_eps and signed from b.py without running it: exec only the function defs
ns={}
exec(src.split("convs=")[0],ns)   # imports, loads B arrays, defines make_eps
eps=ns['make_eps'](list(range(8)))
def signed(mask):
    S=np.zeros((64,64))
    for i,e1 in enumerate(Mp):
        for j,e2 in enumerate(Mp):
            if mask[i,j]: S[i,j]=eps(e1,e2)
    return S
Sfull=signed(Bm)
col0=lambda h: tuple(CH.colour(h))==(0,0)
BH=np.zeros((64,64)); BT=np.zeros((64,64))
for i,e1 in enumerate(Mp):
    for j,e2 in enumerate(Mp):
        if Bm[i,j]:
            (BH if col0(add(e1,e2)) else BT)[i,j]=1
variants={'B/15 unsigned (all 60 roots)':Bm/15,'B_H/6 unsigned (colourless)':BH/6,'B_T/9 unsigned (triplet)':BT/9,'B0/3 unsigned (neutral)':B0/3,
          'S/15 signed (all 60)':Sfull/15,'S0/3 signed neutral (conference gauge)':S0/3}
def build(Bn,k,m):
    Z=np.kron(T1,Bn)            # (link (x) label): index a*64+i ; L->R
    X=np.block([[np.zeros((512,512)),Z.T],[Z,np.zeros((512,512))]]).astype(complex)
    # ordering inside blocks: (link a, label i)
    Ul=np.kron(VL(k),np.eye(64)); Ur=np.kron(VR(k),np.eye(64))
    U0b=np.block([[Ul,np.zeros((512,512))],[np.zeros((512,512)),Ur]])
    w,v=np.linalg.eigh(X); M=(v*np.exp(-1j*m*w))@v.conj().T
    return M@U0b,X,U0b
rng=np.random.default_rng(5)
res={}
for name,Bn in variants.items():
    sv=np.linalg.svd(Bn,compute_uv=False)   # 64 singular values
    r={'singular_values_of_Bn':{str(k):v for k,v in sorted(Counter(np.round(sv,6).tolist()).items(),reverse=True)}}
    devs=[]
    for t in range(3):
        k=rng.uniform(-2.5,2.5,3); m=rng.uniform(0.1,0.9)
        U,X,U0b=build(Bn,k,m)
        assert np.abs(U.conj().T@U-np.eye(1024)).max()<1e-10
        om=np.sort(np.abs(np.angle(np.linalg.eigvals(U))))
        ph=np.angle(np.linalg.eigvals(VL(k)))
        pred=[]
        for s in sv:
            for p in ph:
                w=np.arccos(np.clip(np.cos(m*s)*np.cos(p),-1,1)); pred+=[w,w]     # +-omega pair per (sector, phase): count 2 per pair
        # each sector r (16 states) gives 8 values of phi_j -> 8 pairs; abs(angle) of the pair gives omega twice
        pred=np.sort(np.array(pred))
        # prediction has 64*8*2=1024 entries: good
        devs.append(float(np.abs(om-pred).max()))
    r['max_deviation_cos(w)=cos(m*sigma)cos(phi_j)_(3 random k,m)']=devs
    res[name]=r; print(name,r)
out['law']=res
# at rest check: first-order: masses m*sigma at k=0 for the flat pair
# ---- charges conserved by the crossing
def labcharge(f):
    return np.array([float(f(e)) for e in Mp]+[-float(f(e)) for e in Mp])   # M- position j is f=-e_j
Qs={'Q_el':CH.electric,'T3':CH.weak,'Y':CH.hyper_A,'colour1':lambda r:CH.colour(r)[0],'colour3':lambda r:CH.colour(r)[1],
    'copy_number_charge(node6 coeff)':lambda r:r[5],'A3_weight0':lambda r:a3w(r)[0],'A3_weight1':lambda r:a3w(r)[1],'A3_weight2':lambda r:a3w(r)[2]}
cons={}
for name,Bn in variants.items():
    k=np.array([.3,-.5,.9]); U,X,U0b=build(Bn,k,0.4)
    row={}
    for qn,f in Qs.items():
        q=labcharge(f); Qd=np.diag(np.tile(q,8) if False else np.kron(np.ones(1),np.concatenate([np.kron(np.ones(8),np.ones(1))])) ) if False else None
        # state index: block (L:0..511, R:512..1023); inside block a*64+i ; label charge: L: q[i], R: q[64+i]
        qv=np.concatenate([np.tile(q[:64],8),np.tile(q[64:],8)])
        row[qn]=float(np.abs(qv[:,None]*X-X*qv[None,:]).max())
    cons[name]=row; print(name,{k:round(v,3) for k,v in row.items()})
out['charge_commutators_|[Q,X]|max']=cons
# ---- antiunitary C = P K, P=[[0,YR],[YL,0]] (x) 1_64
def solve_Y(A_fun,B_fun,sgn,nk=5):
    ks=[rng.uniform(-2.5,2.5,3) for _ in range(nk)]
    A=[A_fun(k) for k in ks]; Bk=[B_fun(sgn*k) for k in ks]
    N,s=nullspace(A,Bk,conj=True)
    return N
for sgn in (1,-1):
    NL=solve_Y(VL,VR,sgn); NR=solve_Y(VR,VL,sgn)     # Y_L conj(VL(k)) = VR(sgn k) Y_L ; Y_R conj(VR(k)) = VL(sgn k) Y_R
    out['antiunitary_intertwiner_dims_sgn=%d'%sgn]={'YL(VL->VR)':len(NL),'YR(VR->VL)':len(NR)}
    print('sgn',sgn,'dims',len(NL),len(NR))
    if len(NL)==1 and len(NR)==1:
        YL=NL[0]/np.sqrt(np.trace(NL[0].conj().T@NL[0])/8); YR=NR[0]/np.sqrt(np.trace(NR[0].conj().T@NR[0])/8)
        print(' YL unitary',np.abs(YL.conj().T@YL-np.eye(8)).max(),' YR unitary',np.abs(YR.conj().T@YR-np.eye(8)).max())
        # C^2 = P conj(P): blocks YR conj(YL) (on L), YL conj(YR) (on R)
        c2L=YR@YL.conj(); out['C2_sgn=%d'%sgn]={'YR conj(YL) is multiple of 1':float(np.abs(c2L/c2L[0,0]-np.eye(8)).max()),'scalar':str(np.round(c2L[0,0],4))}
        print(' C^2 block scalar',np.round(c2L[0,0],4),'dev from scalar',np.abs(c2L/c2L[0,0]-np.eye(8)).max())
        # relative phase of YR vs YL allowed: fix so that Y_R T1 Y_L^-1 = +-T1^T
        Mx=YR@T1@np.linalg.inv(YL)
        cand=Mx@np.linalg.inv(T1.T)
        out['YR T1 YL^-1 vs T1^T_sgn=%d'%sgn]={'ratio_is_scalar_dev':float(np.abs(cand/cand[0,0]-np.eye(8)).max()),'ratio':str(np.round(cand[0,0],4))}
        print(' Y_R T1 Y_L^-1 (T1^T)^-1: scalar dev',np.abs(cand/cand[0,0]-np.eye(8)).max(),' value',np.round(cand[0,0],4))
        # full test: C U C^-1 = U(sgn k)?  with phases: YR -> YR*e^{i a}, so condition on X: need ratio = +1 (symmetric Bn) or -1 (antisymmetric Bn)
        for name,Bn in variants.items():
            sym=np.allclose(Bn,Bn.T); anti=np.allclose(Bn,-Bn.T)
            target=-1 if sym else 1   # C is antilinear: C e^{-imX} C^-1 = e^{+im CXC^-1}; need CXC^-1 = -X
            # choose phase a so ratio=target: ratio scales e^{-ia} when YR-> e^{ia}YR? Y_R T1 Y_L^-1 scales e^{ia} (YR antilinear unitary part) -> choose
            a=np.angle(target/cand[0,0])
            YRp=YR*np.exp(1j*a)
            Pm=np.block([[np.zeros((512,512)),np.kron(YRp,np.eye(64))],[np.kron(YL,np.eye(64)),np.zeros((512,512))]])
            k=np.array([.3,-.5,.9]); m=0.37
            U,X,U0b=build(Bn,k,m)
            Uk,_,_=build(Bn,sgn*k,m)
            dev=np.abs(Pm@U.conj()@np.linalg.inv(Pm)-Uk).max()
            c2=Pm@Pm.conj(); c2s=c2[0,0]
            out.setdefault('C_symmetry_check_sgn=%d'%sgn,{})[name]={'|C U(k) C^-1 - U(sgn k)|':float(dev),'C^2 scalar':str(np.round(c2s,4)),'C^2 is scalar':bool(np.abs(c2-c2s*np.eye(1024)).max()<1e-8),'Bn symmetric':bool(sym),'Bn antisymmetric':bool(anti)}
            print('  ',name,'C-dev',round(float(dev),12),'C^2',np.round(c2s,3),'sym',sym,'anti',anti)
json.dump(out,open(P+'c_results.json','w'),indent=1,default=str)
