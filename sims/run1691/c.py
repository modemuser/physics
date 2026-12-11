import sys; sys.path.insert(0,'<local-path>')
from lib89 import *
sys.path.insert(0,'<local-path>')
from t1 import AR
R={}
# ---------- Task 2: signed count
M=Mfam(D2)
W=np.abs(M)**2; Pm=W/W.sum(axis=1,keepdims=True)
R['row-normalised |M|^2 (stay, hop, hop)']=Pm[0].tolist()
w,v=np.linalg.eig(Pm.T); i=np.argmin(np.abs(w-1)); st=np.real(v[:,i]/v[:,i].sum())
R['stationary distribution']=st.tolist()
p=st[0]; R['p(1-p) at stationary p']=float(p*(1-p))
R['2p(1-p) unlike-event rate of two independent draws']=float(2*p*(1-p))
dn=lambda n:(n-1)/n**2
R['delta_n=(n-1)/n^2 for n=2,3,4,5,6,9']={n:dn(n) for n in (2,3,4,5,6,9)}
# BOT-343: counts na, nb: na nb/T^2 = 2/9 iff one count twice the other (check)
R['BOT-343: na nb/T^2 for (T/3,2T/3), T=6,9,30']=[ (T//3)*(2*T//3)/T**2 for T in (6,9,30)]
# per-tick vs per-third: if angle moves 2/9 per tick, three thirds each delta=2/27 : flux 2/9
d=2/27; Mx=Mfam(d); lam=np.linalg.eigvalsh(Mx); m=np.sort(lam**2)
R['delta=2/27 (2/9 per tick): masses ratios, Q']=[float(m[1]/m[0]),float(m[2]/m[1]),float(m.sum()/np.sqrt(m).sum()**2)]
# ---------- thirds with nu
def VLd(k,nu,Uf_f,Uf_b):
    A=L57.Astar(k); B=L57.Arev(k)
    Ab=np.kron(np.exp(-1j*nu)*A,Uf_f); Bb=np.kron(np.exp(1j*nu)*B,Uf_b); Zb=np.zeros_like(Ab)
    return np.kron(L57.Rev,np.eye(3))@np.block([[Ab,Zb],[Zb,Bb]])@np.kron(L57.S8,np.eye(3))
def Ufd(d): 
    H=[event(0,1,d),event(1,2,d),event(2,0,d)]; return H[2]@H[1]@H[0]
Rf=np.eye(3)[[0,2,1]].astype(complex)
Xk=lambda K: swapX(np.kron(T1,K))
def build_R(k,nu,Uf_f,Uf_b):
    VLm=VLd(k,nu,Uf_f,Uf_b); T=np.kron(T1,np.eye(3))
    return np.linalg.inv(T@VLm@T.T)     # R hand by T1 route
def study(nu,delta,opt):
    Uf=Ufd(delta)
    Ub={'B1 Uf^dag (reverse order, same events)':Uf.conj().T,'B2 conj(Uf)=Uf(-delta) (conjugate hand)':Ufd(-delta),'B3 Uf(-delta)^dag':Ufd(-delta).conj().T,'B0 same Uf both blocks':Uf}[opt]
    out={}
    z=np.zeros(3); VLm=VLd(z,nu,Uf,Ub)
    ph=np.angle(np.linalg.eigvals(VLm)); out['L tick rest eigenphases (sorted |.|, unique 4 dp)']=np.unique(np.round(np.sort(np.abs(ph)),4)).tolist()
    VRm=build_R(z,nu,Uf,Ub)
    U0=np.block([[VLm,np.zeros((24,24))],[np.zeros((24,24)),VRm]])
    for lab,K in (('K=1',np.eye(3)),('K=R',Rf)):
        X=Xk(K); dev=float(np.abs(X@U0@X-np.linalg.inv(U0)).max())
        out['involution dev '+lab]=dev
    out['unitary dev of R hand']=float(np.abs(VRm.conj().T@VRm-np.eye(24)).max())
    return out
res={}
for nu in (2/3,):
    for opt in ('B0 same Uf both blocks','B1 Uf^dag (reverse order, same events)','B2 conj(Uf)=Uf(-delta) (conjugate hand)','B3 Uf(-delta)^dag'):
        res['nu=%.4f, delta=nu/3, %s'%(nu,opt)]=study(nu,nu/3,opt)
R['thirds with nu (flux = nu = 3 delta)']=res
# Uf eigenphases and whether they carry Brannen structure
rows=[]
for d in (2/27,2/9,0.3,np.pi/12,0.5,1.0):
    th=np.sort(np.angle(np.linalg.eigvals(Ufd(d)))); rows.append([float(d),th.tolist(),float(np.trace(Ufd(d)).real),float(np.trace(Ufd(d)).imag)])
R['Uf(delta) eigenphases, trace']=rows
# is Uf related to the sum M? compare Hermitian part / log
d=D2; Uf=Ufd(d); Mx=Mfam(d)
R['|Uf - exp(-i a (M-1))| best a over scan (relative)']=float(min(np.abs(Uf-expm(-1j*a*(Mx-np.eye(3)))).max() for a in np.linspace(0,3,3001)))
# eigenvectors of Uf vs M: do they commute (same Fourier basis)?
R['[Uf, M] norm at delta=2/9']=float(np.abs(Uf@Mx-Mx@Uf).max())
# ordered product phases as function of nu for fixed order: eigenphases of Uf(nu/3) scan
sc=[]
for nu in np.linspace(0,np.pi,7):
    th=np.sort(np.angle(np.linalg.eigvals(Ufd(nu/3)))); sc.append([float(nu),th.tolist()])
R['scan nu: eigenphases of Uf(nu/3)']=sc
# at what nu is flux = 2/3: trivial
R['common nu needed for flux 2/3']=2/3
# ---------- Task 3: quarks
def Qm(m): m=np.array(m,float); return m.sum()/np.sqrt(m).sum()**2
sets={'leptons e,mu,tau (MeV)':[0.51099895,105.6583755,1776.86],
 'up PDG-like low scale (2.16 MeV, 1.27 GeV, 172.7 GeV)':[2.16,1270,172700],
 'up at M_Z-ish (1.27 MeV, 0.62 GeV, 171.7 GeV)':[1.27,620,171700],
 'up at 2 GeV for u,c with pole t (2.16,1.27e3,172.7e3), c at m_c(m_c)=1.27 -> alt c 1.5 GeV':[2.16,1500,172700],
 'down low (4.67 MeV, 93.4 MeV, 4.18 GeV)':[4.67,93.4,4180],
 'down at M_Z-ish (2.7 MeV, 55 MeV, 2.9 GeV)':[2.7,55,2900],
 'down alt (4.7, 93, 4.7 GeV pole-ish)':[4.7,93,4700]}
qt={}
for k_,m in sets.items():
    q=Qm(m); r2=(3*q-1)/2; qt[k_]=[float(q),float(r2),float(np.sqrt(r2))]
R['quark and lepton Q, r^2=(3Q-1)/2, r (guide masses remembered, running not handled)']=qt
R['Q(r^2) for r^2 = 1/2, 3/5, 7/9, 3/4, 5/6']={x:float((1+2*r2)/3) for x,r2 in (('1/2',.5),('3/5',.6),('7/9',7/9),('3/4',.75),('5/6',5/6))}
# the quarks as a function of scale: crude: Q_up spread between two scale choices, Q_down
R['spread of Q_up between scales']=[qt[k_][0] for k_ in qt if k_.startswith('up')]
R['spread of Q_down between scales']=[qt[k_][0] for k_ in qt if k_.startswith('down')]
R['colour nine: p=1/9, p(1-p)=8/81']=8/81
json.dump(R,open('<local-path>','w'),indent=1,default=str)
for k_,v in R.items(): print(k_,':',json.dumps(v,default=str)[:900])
