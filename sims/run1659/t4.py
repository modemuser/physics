from lib1659 import *
# triplet sector of V_L at k=0 (phase pi), S_a=2G_a, Cartesian basis
V0=VL(np.zeros(3)); w,v=np.linalg.eig(V0); idx=[i for i in range(8) if abs(w[i]+1)<1e-8]
Qm,_=np.linalg.qr(v[:,idx]); h=1e-6
G=[]
for a in range(3):
    e=np.zeros(3); e[a]=h; dV=(VL(e)-VL(-e))/(2*h)
    g=Qm.conj().T@dV@Qm/1j; g=(g+g.conj().T)/2; G.append(g)   # includes V0 = -1 factor: V=-(1 - i k.G') => G here = -G'
print('cas (sum G^2)',np.round(np.linalg.eigvalsh(sum(g@g for g in G)),4))
S=[2*g for g in G]
comm=S[0]@S[1]-S[1]@S[0]; sg=1 if abs(comm-1j*S[2]).max()<1e-5 else -1
S=[sg*s for s in S]
es=[]
for a in range(3):
    ww,vv=np.linalg.eigh(S[a]); es.append(vv[:,np.argmin(abs(ww))])
M=np.array(es).T
def el(a,b,c): return M[:,b].conj()@S[a]@M[:,c]
ph=el(0,1,2)/(-1j); M[:,2]/=ph/abs(ph); ph=el(1,2,0)/(-1j); M[:,0]/=ph/abs(ph); ph=el(2,0,1)/(-1j); M[:,1]/=ph/abs(ph)
eps=np.zeros((3,3,3)); eps[0,1,2]=eps[1,2,0]=eps[2,0,1]=1; eps[0,2,1]=eps[2,1,0]=eps[1,0,2]=-1
err=max(abs(np.array([[ [M[:,b].conj()@S[a]@M[:,c] for c in range(3)] for b in range(3)] for a in range(3)])[a]-(-1j*eps[a])).max() for a in range(3))
print('cartesian basis err',err,' sgn',sg)
EM=Qm@M   # 8x3 cartesian triplet vectors
print('Cartesian triplet vectors (8x3) real?',abs(EM.imag).max()); 
def tripband(K):
    ev,vec=np.linalg.eig(VL(K)); ph=np.angle(ev); th=theta(K)
    out={}
    for lab,t in (('pi-th',np.pi-th),('pi',np.pi),('-pi+th',-(np.pi-th))):
        d=abs(np.exp(1j*ph)-np.exp(1j*t)); i=int(np.argmin(d)); v=vec[:,i]/np.linalg.norm(vec[:,i]); out[lab]=(ph[i],v,d[i])
    return out
rng=np.random.default_rng(1)
rows=[]
for Kn,d in ((0.1,(1,2,2)),(0.4,(1,2,2)),(1.0,(1,2,2)),(1.0,(0,0,1)),(1.0,(1,1,0)),(2.0,(1,1,1))):
    d=np.array(d,float); d/=np.linalg.norm(d); K=Kn*d
    tb=tripband(K); S_h=sum(d[a]*(-1j*eps[a]) for a in range(3))
    line='K=%.2f %s: theta(K)=%.6f 2theta(K/2)=%.6f diff=%.2e | '%(Kn,tuple(np.round(d,3)),theta(K),oms(K),oms(K)-theta(K))
    for lab,(p,v,dd) in tb.items():
        c=EM.conj().T@v; wgt=np.linalg.norm(c)**2
        cm=c
        hel=(cm.conj()@S_h@cm).real/max(wgt,1e-12)
        # direction of cartesian vector (real part axis) : for 'pi' state vector direction
        dirc=np.abs(c)/np.linalg.norm(c)
        line+='%s: phase=%.5f w_cart=%.4f h=%+.3f | '%(lab,p,wgt,hel)
        if lab=='pi':
            cc=c*np.exp(-1j*np.angle(c[np.argmax(abs(c))])); line+='[pi vec/K-hat cos=%.6f] '%abs(cc@d/np.linalg.norm(cc))
    print(line)
