from lib18 import *
import json
res={}
def joint(T,P):
    rng=np.random.default_rng(3); a,b=rng.normal(size=2)
    # combine normal commuting unitaries: eigen of a*T+b*P is generic -> joint eigenvectors; ensure commuting
    w,v=np.linalg.eig(a*T+b*P+0.37*(T@P))
    v,_=np.linalg.qr(v) if False else (v,None)
    out=[]
    for j in range(8):
        x=v[:,j]/np.linalg.norm(v[:,j])
        out.append((np.angle(x.conj()@T@x), np.angle(x.conj()@P@x), abs(T@x-np.exp(1j*np.angle(x.conj()@T@x))*x).max(), abs(P@x-np.exp(1j*np.angle(x.conj()@P@x))*x).max()))
    return out
for hops,d,s in (((0,1,2),0,1),((0,1,2),1,1),((0,1,2),2,1),((2,1,0),0,-1)):
  for q in (0.0,0.02,0.1,0.3,0.8):
    k=np.array([q]*3); P,_=Pstep(k,hops,d,s); T=TII(k,hops,d)
    rows=joint(T,P)
    tab=[]
    for wT,wP,e1,e2 in rows:
        # wP*3 + wT = 2 pi j
        j=(3*wP+wT)/(2*np.pi); tab.append((round(wT,5),round(wP,5),round(j,4),max(e1,e2)))
    tab.sort()
    nm='%s d%d q=%g'%(''.join('xyz'[a] for a in hops),d,q)
    print(nm); 
    for r in tab: print('   T-phase %9.5f  P-phase %9.5f  j=(3p+w)/2pi=%7.4f  eigerr %.1e'%r)
    res[nm]=tab
json.dump(res,open('t5_results.json','w'))
