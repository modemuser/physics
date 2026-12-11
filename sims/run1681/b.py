import numpy as np, json, sympy as sp
from scipy.optimize import brentq
RES={}
s2=np.sqrt(2)
def Hd(d,i,j,n=3):
    H=np.eye(n,dtype=complex)
    H[i,i]=1/s2;H[j,j]=-1/s2;H[i,j]=np.exp(-1j*d)/s2;H[j,i]=np.exp(1j*d)/s2
    # identity on other wires: only the pair block is H
    for k in range(n):
        if k not in (i,j): H[k,k]=1
    return H
def Mn(d,n):
    M=np.zeros((n,n),dtype=complex)
    for i in range(n): M+=Hd(d,i,(i+1)%n,n)
    return M
# check H^2=1 and n-gon eigenvalues
d=2/9
for n in range(3,9):
    M=Mn(d,n); ev=np.sort(np.linalg.eigvalsh(M))
    th=np.sort([(n-2)+s2*np.cos(d+2*np.pi*k/n) for k in range(n)])
    lam=th; Q=np.sum(lam**2)/np.sum(np.abs(lam))**2
    mr=(lam.max()/lam.min())**2 if lam.min()>0 else np.inf
    # window: min eigenvalue over delta
    mn=min(((n-2)+s2*np.cos(dd+2*np.pi*np.arange(n)/n)).min() for dd in np.linspace(0,2*np.pi/n,200))
    print(n,'err',np.abs(ev-th).max(),'Q(d=2/9)',round(Q,4),'Qformula',round(((n-2)**2+1)/(n*(n-2)**2),4),'a/|b|*',(n-2)/(1/s2),'min eig over delta',round(mn,3))
    RES['ngon_%d'%n]=dict(err=float(np.abs(ev-th).max()),Q=float(Q),Qformula=((n-2)**2+1)/(n*(n-2)**2),mineig=float(mn))
# Q=2/3 for n=3 only
print('n-gon Q=2/3 only n=3:',[ (n,((n-2)**2+1)/(n*(n-2)**2)) for n in range(3,8)])
# flux generalisation n*p(1-p), p=1/n -> (n-1)/n ; delta_n=(n-1)/n^2
for n in (3,4,5):
    dn=(n-1)/n**2; lam=np.array([(n-2)+s2*np.cos(dn+2*np.pi*k/n) for k in range(n)])
    print('n',n,'delta_n',dn,'flux',n*dn,'masses lam^2 sorted',np.sort(lam**2).round(4))
# ---- square options
def lam3(d): return np.array([1+s2*np.cos(d+2*np.pi*k/3) for k in range(3)])
def P3():
    P=np.zeros((3,3));
    for i in range(3):P[(i+1)%3,i]=1
    return P
P=P3()
def M3(d): return np.eye(3)+(np.exp(1j*d)*P+np.exp(-1j*d)*P.T)/s2
d=2/9
M=M3(d); Mm=M3(-d)
def sv(A): return np.sort(np.linalg.svd(A,compute_uv=False))
print('M ev',np.sort(np.linalg.eigvalsh(M)))
opts={'M (linear)':M,'M M (same sense)':M@M,'M M^T=M M(-d) (opposite sense)':M@M.T,'M^dag M':M.conj().T@M}
for k,A in opts.items():
    s=sv(A); print(k,'singular values',s.round(5),'ratios',(s[1]/s[0]).round(3),(s[2]/s[1]).round(3))
    RES['opt_'+k]=dict(sv=s.tolist(),r21=float(s[1]/s[0]),r32=float(s[2]/s[1]))
print('guide: 206.77, 16.818')
# opposite sense product eigenvalues = lam_n lam_-n
l=lam3(d); print('lam_n',l,'lam1*lam2',l[1]*l[2],'lam0^2',l[0]**2)
# M^2 as sum of events
H=[Hd(d,0,1),Hd(d,1,2),Hd(d,2,0)]
S=sum(H); print('sum H = M err',np.abs(S-M).max()); 
cross=sum(H[i]@H[j] for i in range(3) for j in range(3) if i!=j)
print('M^2 - 3 - sum_{i!=j}HiHj err',np.abs(M@M-3*np.eye(3)-cross).max())
# ordered cross terms in the fixed order only (i<j cyclic 12,23,31 -> pairs (1,2),(2,3),(3,1)) vs reversed
fo=sum(H[i]@H[(i+1)%3] for i in range(3)); ro=sum(H[(i+1)%3]@H[i] for i in range(3))
print('first-order-only product eigen (fixed order)',np.sort(np.abs(np.linalg.eigvals(fo))), ' note not Hermitian')
# T-dwell holonomy: D C with C the 7-cycle, D=diag(e^{-i nu T}), T=(0,1,1,1,1,0,0)
nu=0.3
C=np.zeros((7,7));
for k in range(7):C[(k+1)%7,k]=1
Tn=np.array([0,1,1,1,1,0,0]); D=np.diag(np.exp(-1j*nu*Tn))
ev=np.linalg.eigvals(D@C); print('dwell: ev^7',np.round(ev**7,6)[:3],'expected',np.exp(-1j*nu*4))
Dg=D@C@np.linalg.inv(D); print('gauge-type (arrival minus departure) ev^7',np.round(np.linalg.eigvals(Dg)**7,6)[:2])
# ---- fixed point Phi = k * mu' * lam_n(Phi/3)^2 ; solve mu' needed for Phi=2/3
d0=2/9; lam=lam3(d0); 
for n,l in zip(range(3),lam):
    for kk in (1,3,4,7):
        mu_needed=(2/3)/(kk*l**2); print('n',n,'lam',round(l,4),'count k',kk,'mu needed for Phi=2/3:',round(mu_needed,4))
# iteration for small mu'
for mup in (1e-3,1e-2,0.039,0.1,0.3):
    for kk in (4,):
        dd=0.0
        for it in range(2000):
            Phi=kk*mup*max(lam3(dd)**2); dd=Phi/3
        print('mu',mup,'k',kk,'fixed point Phi',round(Phi,5),'delta',round(dd,5),'masses lam^2',(lam3(dd)**2).round(4))
# at tiny delta mass ratios
for dd in (1e-3,1e-2,0.05,2/27,2/9):
    m=np.sort(lam3(dd)**2); print('delta',round(dd,4),'ratios',round(m[1]/m[0],3),round(m[2]/m[1],3))
# ---- scan quark guide
def ratios(dd):
    m=np.sort(lam3(dd)**2); return m
ds=np.linspace(1e-4,2*np.pi/3,200000)
def lam_min(dd): return lam3(dd).min()
best={}
for name,(a,b) in {'lepton':(206.77,16.818),'up (m_c/m_u,m_t/m_c)':(590,136),'down (m_s/m_d,m_b/m_s)':(20,44)}.items():
    bestv=None
    for dd in np.linspace(0,np.pi/3,400001):
        l=lam3(dd)
        if l.min()<=0: continue
        m=np.sort(l**2); e=abs(np.log(m[1]/m[0]/a))+abs(np.log(m[2]/m[1]/b))
        if bestv is None or e<bestv[0]: bestv=(e,dd,m[1]/m[0],m[2]/m[1])
    print(name,'best delta in window, err(log)',bestv); best[name]=bestv
RES['quark_scan']={k:[float(x) for x in v] for k,v in best.items()}
# quark Q from masses (MeV, from memory, guide)
for name,m in {'up':(2.16,1270,172700),'down':(4.67,93.4,4180),'lepton':(0.511,105.658,1776.86)}.items():
    m=np.array(m); print(name,'Q',m.sum()/np.sqrt(m).sum()**2)
    RES['Q_'+name]=float(m.sum()/np.sqrt(m).sum()**2)
# r=|b|/a from Q
for name,Q in (('up',0.85),('down',0.731)):
    r2=(3*Q-1)/2; print(name,'r^2',r2,'r',np.sqrt(r2))
# ---- fourth copy: 4-copy space, identity padding on untouched wires; triangle events only
N=4
def Hd4(d,i,j):
    H=np.eye(4,dtype=complex); H[i,i]=1/s2;H[j,j]=-1/s2;H[i,j]=np.exp(-1j*d)/s2;H[j,i]=np.exp(1j*d)/s2; return H
M4=Hd4(d,0,1)+Hd4(d,1,2)+Hd4(d,2,0)
ev4=np.sort(np.linalg.eigvalsh(M4)); print('4-copy sum of three events, padded identity: eigenvalues',ev4)
RES['fourth_copy_padded']=ev4.tolist()
print('m4/m_tau (lambda^2 ratio)',(3/lam3(d).max())**2)
RES['m4_over_mtau']=float((3/lam3(d).max())**2)
# four-gon of 4 copies (events (1,2),(2,3),(3,4),(4,1))
M44=sum(Hd4(d,i,(i+1)%4) for i in range(4)); print('4-gon eigen',np.sort(np.linalg.eigvalsh(M44)))
# per tick reading: flux Phi=2/9 -> delta=2/27
dd=2/27; m=np.sort(lam3(dd)**2); print('Phi=2/9: delta=2/27 ratios',m[1]/m[0],m[2]/m[1])
RES['phi_2over9']=[float(m[1]/m[0]),float(m[2]/m[1])]
json.dump(RES,open('<local-path>','w'),indent=1,default=str)
