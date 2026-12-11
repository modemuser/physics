# Second part of run 1324: the packet's period against the walk's OWN spectrum (weighted mean spacing of the levels it holds).
import numpy as np, json, sys
sys.argv=['x']; exec(open('sims/run1324/run.py').read().split("res = []")[0])
out=[]
for m,w in [(0.1,0.01),(0.1,0.04),(0.3,0.02),(0.5,0.01),(0.5,0.04)]:
    x,th,N=build(m,w); U=stepmat(th); lam,V=np.linalg.eig(U); E=-np.angle(lam)
    sel=np.where((E>0)&(E<m+0.45))[0]; o=sel[np.argsort(E[sel])]; Es=E[o]; Vs=V[:,o]
    W=w*np.sqrt(m/np.tan(m)); wid=np.sqrt(1/(np.tan(m)*W)); x0=-3*wid
    A=np.exp(-(x-x0)**2/(4*wid**2)).astype(complex); psi=np.concatenate([A,A]); psi/=np.linalg.norm(psi)
    # eigenvectors of a unitary are orthogonal when eigenvalues are distinct
    c=np.abs(Vs.conj().T@psi/np.linalg.norm(Vs,axis=0))**2
    nbar=(c*np.arange(len(c))).sum()/c.sum(); wsp=(np.sqrt(c[:-1]*c[1:])*np.diff(Es)).sum()/np.sqrt(c[:-1]*c[1:]).sum()
    print(f"m={m} w={w}: weight on positive branch kept {c.sum():.3f}, mean level {nbar:.2f}, weighted spacing/W {wsp/W:.4f}, period from spectrum {2*np.pi/wsp:.1f}")
    out.append(dict(m=m,w=w,weight_in_branch=float(c.sum()),mean_level=float(nbar),weighted_spacing_over_W=float(wsp/W),period_from_spectrum=float(2*np.pi/wsp)))
json.dump(out,open('sims/run1324/results_packet_vs_spectrum.json','w'),indent=1)
