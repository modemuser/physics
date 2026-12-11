from lib96 import *
import json
def bands(U,k,tol=1e-6):
    Uk=U(k); w,V=np.linalg.eig(Uk); ph=np.angle(w); order=np.argsort(ph); groups=[]
    for i in order:
        if groups and abs(np.exp(1j*ph[i])-np.exp(1j*ph[groups[-1][0]]))<tol: groups[-1].append(i)
        else: groups.append([i])
    return [(ph[g[0]],np.linalg.qr(V[:,g])[0]) for g in groups]
def vgroup(U,k,ph0,h=1e-5):
    g=[]
    for a in range(3):
        e=np.zeros(3); e[a]=h; d=[]
        for s in (+1,-1):
            w=np.angle(np.linalg.eigvals(U(k+s*e))); j=np.argmin(abs(np.exp(1j*w)-np.exp(1j*ph0))); d.append(np.unwrap([ph0,w[j]])[1])
        g.append((d[0]-d[1])/(2*h))
    return np.linalg.norm(g)
R={}
for m,k in ((0.3,[.3,-.7,1.1]),(0.3,[0,0,1.0]),(0.3,[.05,.04,-.03]),(0.6,[.5,.5,.5]),(0.6,[.9,.2,0])):
    k=np.asarray(k,float); U=lambda q: Um(q,m); rows=[]
    print('m',m,'k',k)
    for ph,Q in bands(U,k):
        bx=np.linalg.eigvalsh(Q.conj().T@X1@Q)            # <beta> spectrum in the band
        vg=vgroup(U,k,ph); w=abs(ph)
        smw=np.sin(m)/np.sin(w) if abs(np.sin(w))>1e-9 else float('nan')
        # also <gamma5>-like: the hand imbalance operator diag(1,-1) (x) 1
        G=np.diag(np.r_[np.ones(8),-np.ones(8)]).astype(complex)
        gx=np.linalg.eigvalsh(Q.conj().T@G@Q)
        rows.append((ph,np.round(bx,4).tolist(),np.round(gx,4).tolist(),smw,vg/0.5,np.sqrt(max(1-(vg/.5)**2,0))))
        print('  w %+.4f <X1> %s  <L-R> %s | sin m/sin w %.4f  v/c %.4f  sqrt(1-v2/c2) %.4f'%(ph,np.round(bx,4),np.round(gx,4),smw,vg/0.5,np.sqrt(max(1-(vg/.5)**2,0))))
    R['m=%g k=%s'%(m,k.tolist())]=rows
json.dump(R,open('res3d.json','w'),indent=1,default=str)
