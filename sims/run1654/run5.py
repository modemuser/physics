from lib54 import *
import itertools
OUT={}
w=np.array([.5,.5,.5,.5]); wi=np.array([.5,-.5,-.5,-.5]); P=Lm(w)@Rm(wi)
M=[1j*L[a] for a in range(3)]; S=[1j*R[a] for a in range(3)]
I4=np.eye(4)
print('E_a = M_a S_a:',max(abs(Ea[a]-M[a]@S[a]).max() for a in range(3)))
def Wcn(a,b,sgn=1):   # control: M_b basis, target: sgn*S_a
    return 0.5*(I4+M[b])+0.5*(I4-M[b])@(sgn*S[a])
def nnz(X,t=1e-9): return int((abs(X)>t).sum())
def Dlink(a,k,sgn=1):  # net's move along axis a on the 4 f-links: exp(i k E_a /2); sgn=-1 for b
    return np.diag(np.exp(1j*sgn*k*np.diag(Ea[a])/2))
def Vst(k): return Rev@blk(prod_order(k,(0,1,2)),prod_order(k,(2,1,0)))@S8
res=[]
rng=np.random.default_rng(3)
for shift in (1,2):
  for sgn in (1,-1):
    Wf=[Wcn(a,(a+shift)%3,sgn) for a in range(3)]
    ok=max(abs(Wf[a]@Ea[a]@Wf[a].conj().T-M[a]).max() for a in range(3))
    unit=max(abs(Wf[a]@Wf[a].conj().T-I4).max() for a in range(3))
    # b: W~_a such that W~ (-E_a) W~^dag = M_a : W~_a = W_a M_b
    Wb=[Wf[a]@M[(a+shift)%3] for a in range(3)]
    okb=max(abs(Wb[a]@(-Ea[a])@Wb[a].conj().T-M[a]).max() for a in range(3))
    cyc=max(abs(P@Wf[a]@P.T-Wf[(a+1)%3]).max() for a in range(3))
    # link-walk: A_f(k) = Wz Dz Wz^dag Wy Dy Wy^dag Wx Dx Wx^dag  ; check against F products
    k=rng.uniform(-2,2,3)
    Af=np.eye(4,dtype=complex)
    for a in (0,1,2): Af=Wf[a]@Dlink(a,k[a])@Wf[a].conj().T@Af
    Ab=np.eye(4,dtype=complex)
    for a in (2,1,0): Ab=Wb[a]@Dlink(a,k[a],-1)@Wb[a].conj().T@Ab
    ef=abs(Af-prod_order(k,(0,1,2))).max(); eb=abs(Ab-prod_order(k,(2,1,0))).max()
    # turns
    Txy=[Wf[(a+1)%3].conj().T@Wf[a] for a in range(3)]
    Tbxy=[Wb[(a-1)%3].conj().T@Wb[a] for a in range(3)]  # b order z,y,x: after axis a comes a-1
    print('shift',shift,'sgn',sgn,'W E W^dag=M',ok,'unitary',unit,'b ok',okb,'cyclic P',cyc,'| A_f err',ef,' A_b err',eb,'| nnz turns f',[nnz(T) for T in Txy],'b',[nnz(T) for T in Tbxy])
    res.append((shift,sgn,Wf,Wb,Txy,Tbxy,ef,eb))
# pick shift=1 sgn=1 and analyse
shift,sgn,Wf,Wb,Txy,Tbxy,ef,eb=res[0]
np.set_printoptions(precision=3,suppress=True,linewidth=200)
print('W_x (x2):\n',2*Wf[0])
T=Txy[0]; print('T_yx = W_y^dag W_x (x2):\n',2*T)
print('entry set of 2T:',sorted(set(np.round(2*T.flatten(),3).tolist()),key=lambda z:(z.real,z.imag)))
for nm,X in (('T_yx',Txy[0]),('T_zy',Txy[1]),('T_xz',Txy[2])):
    ords=[m for m in range(1,25) if abs(np.linalg.matrix_power(X,m)-np.eye(4)).max()<1e-9]; print(nm,'order',ords[:1],'eigs',np.round(np.angle(np.linalg.eigvals(X))/np.pi,3))
# product of the three turns around the cycle: T_xz T_zy T_yx
cyc=Txy[2]@Txy[1]@Txy[0]; print('T_xz T_zy T_yx = W_x^dag W_x = 1?',abs(cyc-I4).max())
# on-links tick: N(k) Coin', N f = Dz T_zy Dy T_yx Dx ; N b: order z,y,x : D~x T D~y T D~z
def Nf(k): return Dlink(2,k[2])@Txy[1]@Dlink(1,k[1])@Txy[0]@Dlink(0,k[0])
def Nb(k): return Dlink(0,k[0],-1)@Tbxy[0 if False else 1]@Dlink(1,k[1],-1)@Tbxy[2]@Dlink(2,k[2],-1) if False else None
# explicit: b applies z first: A_b = Wb_x Dx~ Wb_x^dag Wb_y Dy~ Wb_y^dag Wb_z Dz~ Wb_z^dag = Wb_x [Dx~ (Wb_x^dag Wb_y) Dy~ (Wb_y^dag Wb_z) Dz~] Wb_z^dag
Tb_xy=Wb[0].conj().T@Wb[1]; Tb_yz=Wb[1].conj().T@Wb[2]
def Nb(k): return Dlink(0,k[0],-1)@Tb_xy@Dlink(1,k[1],-1)@Tb_yz@Dlink(2,k[2],-1)
Wx_f=Wf[0]; Wz_f=Wf[2]; Wx_b=Wb[0]; Wz_b=Wb[2]
# A_f = Wz [Dz T_zy Dy T_yx Dx] Wx^dag ; A_b = Wx_b [Nb] Wz_b^dag
def N(k): return blk(Nf(k),Nb(k))
Coin=blk(Wx_f.conj().T,Wz_b.conj().T)@S8@blk(Wx_b,Wz_f)@Rev     # k-independent
# V* = Rev diag(Wz Nf Wx^dag, Wx_b Nb Wz_b^dag) S8 ~ N * Coin (cyclic): check spectra and exact conj
def Ulinks(k): return N(np.asarray(k,float))@Coin
mx=0
for _ in range(100):
    k=rng.uniform(-3,3,3); mx=max(mx,cmpset(phases(Ulinks(k)),phases(Vst(k))))
print('on-links tick N(k) Coin spectrum vs V*: max dev',mx)
print('Coin nnz',nnz(Coin),' entries x4:',sorted(set(np.round(4*Coin.flatten(),3).tolist()),key=lambda z:(z.real,z.imag))[:12])
print('Coin is unitary',abs(Coin@Coin.conj().T-np.eye(8)).max(),' Coin^2=1?',abs(Coin@Coin-np.eye(8)).max())
# Coin structure: relation to S8 and Rev
print('Coin Hermitian?',abs(Coin-Coin.conj().T).max())
# N: is D_z T D_y T D_x really only link-diagonal moves? yes by construction. Number of distinct turn matrices:
OUT=dict(ef=ef,eb=eb,spectrum_dev=mx,coin_nnz=nnz(Coin))
# eigenvalues of Coin
print('Coin eigenvalue phases/pi:',np.round(np.sort(np.angle(np.linalg.eigvals(Coin)))/np.pi,3))
# search other (shift,sgn) variants for sparsest coin
for (shift,sgn,Wf2,Wb2,Txy2,Tbxy2,ef2,eb2) in res:
    Tb1=Wb2[0].conj().T@Wb2[1]; Tb2=Wb2[1].conj().T@Wb2[2]
    Nf2=lambda k: Dlink(2,k[2])@Txy2[1]@Dlink(1,k[1])@Txy2[0]@Dlink(0,k[0])
    Nb2=lambda k: Dlink(0,k[0],-1)@Tb1@Dlink(1,k[1],-1)@Tb2@Dlink(2,k[2],-1)
    C2=blk(Wf2[0].conj().T,Wb2[2].conj().T)@S8@blk(Wb2[0],Wf2[2])@Rev
    k=rng.uniform(-3,3,3); dev=cmpset(phases(blk(Nf2(k),Nb2(k))@C2),phases(Vst(k)))
    print('variant shift',shift,'sgn',sgn,'coin nnz',nnz(C2),'spectrum dev',dev,'ef',ef2,'eb',eb2)
np.save('<local-path>',Coin)
json.dump({k:float(v) for k,v in OUT.items()},open('<local-path>','w'),indent=1)
