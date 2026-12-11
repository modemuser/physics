"""run1648 part G: stationary frozen share vs the number of places that mark (body size), 3^4 torus, theta=0.8 and 0 in the region, gamma=1, forward-only start at place 0."""
import sys; sys.argv=['x','1']
exec(open('<local-path>').read().split("res=[]")[0])
out=[]
for nb in [1,2,3,9,27,54,81]:
    for th in [0.8,0.0]:
        thp=np.zeros(len(sites)); thp[:nb]=th
        U=buildU(thp); g=np.zeros(len(sites)); g[:nb]=1.0
        Mk=schur(g)
        psi=np.zeros(N,complex); psi[:4]=0.5
        rows=run(U,Mk,np.outer(psi,psi.conj()),250)
        fl=[r['f'] for r in rows]
        out.append(dict(nb=nb,theta=th,f_T=fl[-1],f_mean_last30=float(np.mean(fl[-30:])),w0=float(np.mean([r['w0'] for r in rows[-50:]]))))
        print(out[-1],flush=True)
        json.dump(out,open('<local-path>','w'),indent=1)
