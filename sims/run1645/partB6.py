import os
os.environ["OMP_NUM_THREADS"]="2"
import sys, json, numpy as np
sys.path.insert(0,"<local-path>")
from lib import links,S8
exec(open("<local-path>").read().split("pi=np.pi")[0])
pi=np.pi
svec=np.array([H4[1],H4[2],H4[3]]).T   # s_i = (H4[1][i],H4[2][i],H4[3][i]) -> columns i
def pof(k): return svec@np.array(k)   # p_i = k.s_i
Jp_m=np.array(Jp); Jm_m=np.array(Jm)
def analyse(be,gs,gd,k=(0,0,0.04),label=""):
    S=coin(0,be,gs,gd); p=pof(k)
    Um=U(p,S); w,V=np.linalg.eig(Um)
    ph_=np.angle(w); khat=np.array(k)/np.linalg.norm(k)
    print(label,"beta,gs,gd=",round(be,3),round(gs,3),round(gd,3)," k=",k)
    # group eigenvalues
    order=np.argsort(ph_)
    for i in order:
        x=V[:,i]; Js=Jp_m@x; Jd=Jm_m@x; s0=u[0]@x; s1=u[1]@x
        ns=np.linalg.norm(Js)**2; nd=np.linalg.norm(Jd)**2
        par_s=abs(khat@Js)**2/max(ns,1e-30); par_d=abs(khat@Jd)**2/max(nd,1e-30)
        print(f"  phase {ph_[i]:+.4f}  weights: u0 {abs(s0)**2:.2f} u1 {abs(s1)**2:.2f} Js {ns:.2f} Jd {nd:.2f}  frac||k: Js {par_s:.2f} Jd {par_d:.2f}")
import sys
analyse(pi,pi,pi,label="S8")
analyse(0,pi,pi,label="block (no exchange of sums)")
analyse(0,pi/2,-pi/2,label="quarter turns on J_f+J_b / J_f-J_b")
analyse(pi,pi/2,-pi/2,label="same, beta=pi")
print("=========== other directions")
for k in [(0.04,0.04,0),(0.03,0.03,0.03),(0.04,0.02,0.01)]:
    analyse(0,pi/2,-pi/2,k=k,label="quarter turns, dir")
