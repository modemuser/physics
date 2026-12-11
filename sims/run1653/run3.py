import numpy as np, json, itertools, sys
from lib import *
np.set_printoptions(precision=5,suppress=True,linewidth=170)
OUT={}
rng=np.random.default_rng(9)
def F(k,a,kind='L'): return expm(-0.5*k[a]*L[a]) if kind=='L' else expm(0.5*k[a]*R[a])
def Ufw(k): k=np.asarray(k,float); return F(k,2)@F(k,1)@F(k,0)       # x first
def Ubw(k): k=np.asarray(k,float); return F(k,0)@F(k,1)@F(k,2)       # z first
def Vstar(k): k=np.asarray(k,float); return Rev@blk(Ufw(k),Ubw(k))@S8
def Vprobe(k): k=np.asarray(k,float); return Rev@blk(Ufw(k),Ufw(-k))@S8
# check Vprobe == Uprobe
k=rng.uniform(-2,2,3); OUT['Vprobe_vs_Uprobe']=float(abs(Vprobe(k)-Uprobe(k)).max())
OUT['Ub = Uf(-k)^T']=float(abs(Ubw(k)-Ufw(-k).T).max())
# closed form for Vstar
def cmp(p,q):
    p=np.exp(1j*p); q=np.exp(1j*q); used=set(); m=0
    for x in p:
        d=[abs(x-y) if i not in used else 9 for i,y in enumerate(q)]; i=int(np.argmin(d)); used.add(i); m=max(m,d[i])
    return m
def th(k): return 0.5*np.arccos(np.prod(np.cos(np.asarray(k))))
def closedV(k):
    w=omnet(k); t=th(k); return np.array([0,np.pi,w,-w,t,-t,np.pi-t,-(np.pi-t)])
mx=0
for _ in range(300):
    k=rng.uniform(-3,3,3); mx=max(mx,cmp(phases(Vstar(k)),closedV(k)))
OUT['Vstar_closed_form_dev']=float(mx); print('Vstar closed form dev',mx)
ev=0
for _ in range(100):
    k=rng.uniform(-3,3,3)
    for s in itertools.product([1,-1],repeat=3): ev=max(ev,cmp(phases(Vstar(k)),phases(Vstar(k*np.array(s)))))
OUT['Vstar_even_each_k']=float(ev); print('even',ev)
# all 18 opposite-parity orders give same spectrum?
perms=list(itertools.permutations([0,1,2])); par=lambda p: (-1)**sum(1 for i in range(3) for j in range(i+1,3) if p[i]>p[j])
mxo=0; n18=0
def UO(k,order): 
    M=np.eye(4)
    for a in order: M=F(k,a)@M
    return M
for of in perms:
    for ob in perms:
        if par(of)!=par(ob):
            n18+=1
            for _ in range(5):
                k=rng.uniform(-3,3,3)
                U=Rev@blk(UO(k,of),UO(k,ob))@S8
                mxo=max(mxo,cmp(phases(U),closedV(k)))
OUT['18_opposite_parity_orders_dev_from_closedV']=float(mxo); print('18 opposite parity orders',n18,mxo)
# series: theta^2 and omega^2 expansions (numerical coefficient check of quartic)
# theta^2 = |k|^2/4 - Q4(k)/12 ; omega^2 = |k|^2/4 - Q4(k)/48
Q4=lambda k: k[0]**2*k[1]**2+k[0]**2*k[2]**2+k[1]**2*k[2]**2
rows=[]
for n in ([1,2,3],[1,1,1],[1,1,0],[1,0,0]):
    n=np.array(n,float); n/=np.linalg.norm(n)
    for e in (0.1,0.05):
        k=e*n
        t=th(k); w=omnet(k)
        rows.append(dict(n=n.round(3).tolist(),e=e,theta2_minus=float(t*t-e*e/4)/e**4,Q4n=float(Q4(n)),omega2_minus=float(w*w-e*e/4)/e**4))
OUT['quartic_checks']=rows
for r in rows: print(r, 'pred theta:',-r['Q4n']/12,'pred omega:',-r['Q4n']/48)
# speeds: group velocities from d(phase)/dk along n: check 1/2 and differences at order k^2
# helicity classification of Vstar and probe
tz=np.diag([1,-1.]); I2=np.eye(2)
SL=[np.kron(I2,1j*l/2) for l in L]; SR=[np.kron(I2,-1j*r/2) for r in R]
SLb=[np.kron(tz,1j*l/2) for l in L]
J=[SL[a]+SR[a] for a in range(3)]
def groups(U,tol=1e-7):
    ev,V=np.linalg.eig(U); ph=np.angle(ev); idx=np.argsort(ph); out=[]; cur=[idx[0]]
    for i in idx[1:]:
        if abs(np.exp(1j*ph[i])-np.exp(1j*ph[cur[-1]]))<tol: cur.append(i)
        else: out.append(cur); cur=[i]
    out.append(cur)
    if len(out)>1 and abs(np.exp(1j*ph[out[0][0]])-np.exp(1j*ph[out[-1][-1]]))<tol: out[0]+=out.pop()
    res=[]
    for gI in out:
        Q,_=np.linalg.qr(V[:,gI]); res.append((float(np.angle(np.mean(ev[gI]))),Q))
    return res
HEL={}
for name,Uf in (('Vstar',Vstar),):
  for nm,n in (('123',[1,2,3]),('111',[1,1,1])):
    n=np.array(n,float); n/=np.linalg.norm(n); k=0.02*n
    rows=[]
    for ph,Q in groups(Uf(k)):
        h=lambda S: np.round(np.linalg.eigvalsh(Q.conj().T@sum(n[a]*S[a] for a in range(3))@Q),4).tolist()
        J2=float(np.trace(Q.conj().T@sum(j@j for j in J)@Q).real/Q.shape[1])
        tzv=float(np.trace(Q.conj().T@np.kron(tz,np.eye(4))@Q).real/Q.shape[1])
        rows.append(dict(phase=round(ph,5),dim=Q.shape[1],hL=h(SL),hR=h(SR),hLb=h(SLb),hJ=h(J),J2=round(J2,4),tauz=round(tzv,4)))
    HEL[name+nm]=rows
    print('helicity',name,nm)
    for r in rows: print(r)
OUT['helicity']=HEL
# first-order generators
U0=Vstar(np.zeros(3)); w0,v0=np.linalg.eigh((U0+U0.T)/2); h=1e-6
def gens(Uf,lam):
    Vs=v0[:,abs(w0-lam)<1e-8]
    return [-1j*lam*(Vs.conj().T@((Uf(h*np.eye(3)[a])-Uf(-h*np.eye(3)[a]))/(2*h))@Vs) for a in range(3)]
def comdim(Gs):
    n=Gs[0].shape[0]; M=np.vstack([np.kron(G.T,np.eye(n))-np.kron(np.eye(n),G) for G in Gs]); s=np.linalg.svd(M,compute_uv=False); return int((s<1e-6).sum())
def liedim(Gs):
    d=Gs[0].shape[0]; cur=[1j*G for G in Gs]
    for _ in range(5):
        new=[a@b-b@a for a in cur for b in cur]; cur=cur+new
        A=np.array([np.concatenate([m.real.ravel(),m.imag.ravel()]) for m in cur]); u,s,vh=np.linalg.svd(A,full_matrices=False)
        keep=vh[s>1e-6]; cur=[(v[:d*d]+1j*v[d*d:]).reshape(d,d) for v in keep]
        if not cur: break
    return len(cur)
FO={}
n=np.array([1,2,3.])/np.sqrt(14)
for lam in (1,-1):
    Gs=gens(Vstar,lam)
    FO[str(lam)]=dict(dim=Gs[0].shape[0],eig_nG=np.linalg.eigvalsh(sum(n[a]*Gs[a] for a in range(3))).round(5).tolist(),
        eig_sumG2=np.linalg.eigvalsh(sum(g@g for g in Gs)).round(5).tolist(),commutant=comdim(Gs),lie_dim=liedim(Gs),
        max_comm=float(max(abs(Gs[a]@Gs[b]-Gs[b]@Gs[a]).max() for a in range(3) for b in range(3))))
    print('Vstar first-order',lam,FO[str(lam)])
OUT['first_order_Vstar']=FO
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
