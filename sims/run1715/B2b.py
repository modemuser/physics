from B2 import *
Sl=s1d(); c=1/np.sqrt(2)
for g in (np.pi,1.0):
  for K,sh in ((0.1,0.5),(0.2,0.5),(0.4,0.5),(0.8,0.5),(0.4,0.25),(0.4,0.1)):
    out=run(Sl,g,np.array([K*sh]),np.array([K*(1-sh)]),M=384,nphi=480,top=8)
    good=[(round(p,4),round(v[2]/v[1],2),round(v[2],4)) for p,v in out if v[2]/v[1]<0.6 and abs(p)>1e-3 and abs(abs(p)-np.pi)>1e-3]
    print('g=%.2f K=%.2f share=%.2f cK=%.4f: levels (phi, ratio, sigma) excluding 0,pi:'%(g,K,sh,c*K),good,flush=True)
