import os; os.chdir('<local-path>')
import sys; sys.path.insert(0,'<local-path>')
from scat84 import *
import json
def wrap(e): return (e+np.pi)%(2*np.pi)-np.pi
def rates(phi,m,n=600):
    # (a): eps_L in (0,pi), eps_R=eps_L-phi wrapped <0 : left empty, right sea ; (b): eps_L in (-pi,0), eps_R wrapped >0
    om=lambda k: 0
    res={}
    for name,lo,hi in (('a',0,np.pi),('b',-np.pi,0)):
        es=np.linspace(lo,hi,n+2)[1:-1]; tot=[];Ts=[]
        for e in es:
            eR=wrap(e-phi)
            if (name=='a' and eR<0 and abs(e)>m and abs(eR)>m and abs(e)<np.pi-m and abs(eR)<np.pi-m) or (name=='b' and eR>0 and abs(e)>m and abs(eR)>m and abs(e)<np.pi-m and abs(eR)<np.pi-m):
                r=scatter_all(e,e-phi,m); Ts.append(sum(x[3] for x in r)); tot.append(len(r))
            else: Ts.append(0.0); tot.append(0)
        Ts=np.array(Ts); res[name]=dict(R=float(np.trapezoid(Ts,es)/(2*np.pi)),nch=int(max(tot)),es=es.tolist(),Ts=Ts.tolist())
    return res
if __name__=='__main__':
    out={}
    for phi,m in ((1.0,0.25),(0.4,0.25),(0.6,0.25),(1.5,0.25),(2.0,0.25)):
        r=rates(phi,m); out[f'{phi}_{m}']=dict(Ra=r['a']['R'],Rb=r['b']['R'],nch_a=r['a']['nch'],nch_b=r['b']['nch'])
        print(phi,m,out[f'{phi}_{m}'],flush=True)
    json.dump(out,open('results_klein_pred.json','w'),indent=1)
