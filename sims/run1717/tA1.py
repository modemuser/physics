from lib17 import *
import json
dirs=randdirs(100,3)
vers={'I xyz':lambda k:TI(k,(0,1,2)),'I zyx':lambda k:TI(k,(2,1,0)),
 'II xyz d0':lambda k:TII(k,(0,1,2),0),'II xyz d1':lambda k:TII(k,(0,1,2),1),'II xyz d2':lambda k:TII(k,(0,1,2),2),
 'II zyx d0':lambda k:TII(k,(2,1,0),0),'II zyx d1':lambda k:TII(k,(2,1,0),1),'II zyx d2':lambda k:TII(k,(2,1,0),2),
 'V* plain':lambda k:Vstar(k),'V1_y':lambda k:V1(1,k)}
out={}
eps=1e-4
for nm,f in vers.items():
    P=np.array([np.sort(np.abs(np.angle(np.linalg.eigvals(f(eps*d)))))/eps for d in dirs])  # all 8 |phases| sorted
    mean=P.mean(0); spread=np.ptp(P,axis=0)
    out[nm]=dict(mean=np.round(mean,5).tolist(),spread=np.round(spread,6).tolist())
    print(nm,'|w|/eps sorted mean',np.round(mean,4),'spread',np.round(spread,5))
json.dump(out,open('tA1_results.json','w'),indent=1)
