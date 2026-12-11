from lib96 import *
import json
R={}
def bands(U,k,tol=1e-6):
    Uk=U(k); w,V=np.linalg.eig(Uk); ph=np.angle(w); order=np.argsort(ph)
    groups=[]; 
    for i in order:
        if groups and abs(np.exp(1j*ph[i])-np.exp(1j*ph[groups[-1][0]]))<tol: groups[-1].append(i)
        else: groups.append([i])
    out=[]
    for g in groups:
        Q,_=np.linalg.qr(V[:,g]); P=Q@Q.conj().T/len(g)
        out.append((ph[g[0]],len(g),P))
    return out
def vgroup(U,k,ph0,h=1e-5):
    g=[]
    for a in range(3):
        e=np.zeros(3); e[a]=h; d=[]
        for s in (+1,-1):
            w=np.angle(np.linalg.eigvals(U(k+s*e)))
            j=np.argmin(abs(np.exp(1j*w)-np.exp(1j*ph0))); d.append(np.unwrap([ph0,w[j]])[1])
        g.append((d[0]-d[1])/(2*h))
    return np.linalg.norm(g)
def reduced(P):
    Tm=np.block([[np.eye(8),Z8],[Z8,T1.T]]).astype(complex)
    P=Tm@P@Tm.conj().T   # align the R hand by the intertwiner: X1 becomes a plain swap
    rhoH=np.array([[np.trace(P[:8,:8]),np.trace(P[:8,8:])],[np.trace(P[8:,:8]),np.trace(P[8:,8:])]])
    # fb over both hands: index = (hand, fb, link): 16 = [h0: f(4) b(4), h1: f(4) b(4)]
    fb=np.zeros((2,2),complex)
    idx=lambda f: [0+4*f,1+4*f,2+4*f,3+4*f, 8+4*f,9+4*f,10+4*f,11+4*f]
    for f in (0,1):
        for g in (0,1): fb[f,g]=np.trace(P[np.ix_(idx(f),idx(g))])
    return rhoH,fb
def ana(m,k):
    k=np.asarray(k,float); U=lambda q: Um(q,m)
    out=[]
    for ph,d,P in bands(U,k):
        rH,rF=reduced(P)
        cH=abs(rH[0,1]); aH=rH[0,0].real; wH=rH[1,1].real
        cF=abs(rF[0,1]); aF=rF[0,0].real; wF=rF[1,1].real
        vg=vgroup(U,k,ph)
        w=abs(ph)
        out.append(dict(w=float(ph),deg=d,hand_alpha=aH,hand_omega=wH,hand_c=float(cH),hand_det=float(np.linalg.det(rH).real),hand_bloch=float(np.sqrt(max(1-4*np.linalg.det(rH).real,0))),
                        fb_alpha=aF,fb_omega=wF,fb_c=float(cF),fb_det=float(np.linalg.det(rF).real),
                        sinm_sinw=float(np.sin(m)/np.sin(w)) if abs(np.sin(w))>1e-9 else None, vg_over_c=float(vg/0.5),proper=float(np.sqrt(max(1-(vg/0.5)**2,0)))))
    return out
for m,k in ((0.3,[.3,-.7,1.1]),(0.3,[.05,.04,-.03]),(0.6,[.3,-.7,1.1]),(0.3,[0,0,1.0]),(0.3,[0,0,0.0])):
    o=ana(m,k); R['m=%g k=%s'%(m,k)]=o
    print('m',m,'k',k)
    for b in o:
        print('  w %+.4f deg %d | hand: a %.3f o %.3f |c| %.4f det %.4f bloch %.4f | fb: a %.3f o %.3f |c| %.4f det %.4f | sin m/sin w %s | v/c %.4f sqrt(1-v^2/c^2) %.4f'%(b['w'],b['deg'],b['hand_alpha'],b['hand_omega'],b['hand_c'],b['hand_det'],b['hand_bloch'],b['fb_alpha'],b['fb_omega'],b['fb_c'],b['fb_det'],'%.4f'%b['sinm_sinw'] if b['sinm_sinw'] else None,b['vg_over_c'],b['proper']))
json.dump(R,open('res3b.json','w'),indent=1,default=str)
