from lib17 import *
import json
dirs=randdirs(24,5)
vers={'I xyz':lambda k:TI(k,(0,1,2)),'I zyx':lambda k:TI(k,(2,1,0)),
 'II xyz d0':lambda k:TII(k,(0,1,2),0),'II xyz d1':lambda k:TII(k,(0,1,2),1),'II xyz d2':lambda k:TII(k,(0,1,2),2),
 'II zyx d0':lambda k:TII(k,(2,1,0),0),'II zyx d1':lambda k:TII(k,(2,1,0),1),'II zyx d2':lambda k:TII(k,(2,1,0),2)}
def lightband(k):  # V* scalar light band cos w = C
    return np.arccos(np.prod(np.cos(np.asarray(k)/2)))
res={}
for K in (0.05,0.1,0.2):
    w=np.array([lightband(K*d) for d in dirs])/K
    print('V* light band w/|k|  K=%g spread %.2f%% mean %.5f'%(K,100*np.ptp(w)/w.mean(),w.mean()))
    res['Vstar light %g'%K]=100*np.ptp(w)/w.mean()
for nm,f in vers.items():
    scale=3.0 if nm.startswith('I ') else 1.0   # per tick: product of 3 ticks -> divide? we report per product
    for K in (0.05,0.1,0.2):
        P=np.array([np.sort(np.abs(np.angle(np.linalg.eigvals(f(K*d))))) /K for d in dirs])
        # group: unique positive values: sorted 8 values come in +- pairs: take every second (sorted abs pairs)
        P=P[:,::2]
        mean=P.mean(0); pct=100*np.ptp(P,axis=0)/mean
        res[nm+' %g'%K]=dict(mean=mean.tolist(),pct=pct.tolist())
        print(nm,'K=%g'%K,'mean w/K',np.round(mean,4),'spread %',np.round(pct,3))
json.dump(res,open('tA2_results.json','w'),indent=1)
