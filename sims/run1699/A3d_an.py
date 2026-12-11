import json,glob,numpy as np,sys
sys.path.insert(0,'<local-path>')
from lib90 import omnet,theta
out={}
for f in sorted(x for x in glob.glob('<local-path>') if 'summary' not in x):
    d=json.load(open(f)); K=np.array(d['K']); ph=np.array(d['phis']); name=f.split('resA3d_')[1][:-5]
    ws=float(omnet(K)); th=float(theta(K))
    a=d['0.08']; b=d['0.03']
    targets={'+w_s':ws,'-w_s':-ws,'+theta':th,'-theta':-th,'pi-w_s':np.pi-ws,'pi+w_s':-(np.pi-ws),'pi-theta':np.pi-th,'pi+theta':-(np.pi-th)}
    flat=[0,np.pi,-np.pi,np.pi/2,-np.pi/2]
    rep={}
    for g in a:
        A=np.array(a[g]);B=np.array(b[g]);Af=np.array(a['free']);Bf=np.array(b['free'])
        # new delta-like peaks away from the free flat phases
        pk=[round(float(ph[i]),3) for i in range(len(ph)) if B[i]/max(A[i],1e-9)>1.8 and B[i]>1.5 and min(abs(ph[i]-x) for x in flat)>0.12]
        # ratio at the light-cone phases
        rt={}
        for tn,tv in targets.items():
            i=int(np.argmin(np.abs(np.angle(np.exp(1j*(ph-tv))))))
            rt[tn]=(round(float(B[i]/max(A[i],1e-9)),2),round(float(B[i]-Bf[i]),3))
        rep[g]=dict(new_peaks=pk,ratio_and_excess_at=rt)
    out[name]=dict(K=K.tolist(),w_s=ws,theta=th,rep=rep)
    print('==',name,'|K|=%.3f omega_s=%.4f theta=%.4f'%(np.linalg.norm(K),ws,th))
    for g,r in rep.items():
        mx=max(v[0] for v in r['ratio_and_excess_at'].values())
        print('  %-12s new delta-like peaks (not at 0,pi,+-pi/2): %s ; max ratio(eps .03/.08) at light-cone phases %.2f'%(g,r['new_peaks'],mx))
json.dump(out,open('<local-path>','w'),indent=1)
