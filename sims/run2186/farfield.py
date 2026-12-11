"""Far field of the flow each source lays down: nabla^2 A = -4 pi s (CRY-1310's equation; free space,
direct sum A = sum s / |r - x|), tangential A on rings in the equatorial plane; J read from it as
J_d = 2 R^2 A_phi (dipole A = (J/2) x r / r^3 for J = sum x x s); then g_0i = -4 A_i and
Omega = 2 J_d / r^3 (EIN-079; weight -4 and G = 1 put in)."""
import numpy as np, json
from lib2186 import *
N=48; m=0.8; sig=5.0; T=3
refs,cnt=rest_refs(m)
Rs=[30.,45.,67.5,101.25,151.9]
res=dict(N=N,m=m,sig=sig,T=T,Rs=Rs,states={})
def sources(psis):
    fl=np.zeros((3,N,N,N)); pi=np.zeros((3,N,N,N)); E=0; L=S=0
    for p0 in psis:
        E+=energy(p0,m)/len(psis); l,s=Lz_Sz(p0); L+=l/len(psis); S+=s/len(psis)
        p=p0.copy()
        for t in range(T):
            pi+=canon_momentum(p)/(T*len(psis)); f=np.zeros((3,N,N,N)); p=step(p,m,f); fl+=f/(T*len(psis))
    return fl,pi,E,L,S
X=coords(N)
for name,psis in (('rest_up',[packet(N,sig,m,refs[('up','w')])]),
                  ('vortex_mix',[packet(N,sig,m,refs[('up','w')],vortex=1),packet(N,sig,m,refs[('dn','w')],vortex=1)])):
    fl,pi,E,L,S=sources(psis)
    sE=E*fl
    row=dict(E=E,L=L,S=S)
    for lab,src,sh in (('E',sE,[0.5*np.eye(3)[a] for a in range(3)]),('P',pi,[np.zeros(3)]*3)):
        mom=float((X[0]*src[1]-X[1]*src[0]).sum())
        ff=far_tangential(src,sh,Rs)
        Jd=[2*R**2*v for R,(v,sd) in zip(Rs,ff)]
        p=np.polyfit(np.log(Rs),np.log(np.abs([v for v,sd in ff])),1)[0]
        row[lab]=dict(moment=mom,A_phi=ff,J_far=Jd,power=float(p),J_far_over_moment=[j/mom for j in Jd])
    row['sym']=dict(moment=(row['E']['moment']+row['P']['moment'])/2,J_far=[(a+b)/2 for a,b in zip(row['E']['J_far'],row['P']['J_far'])])
    row['sym']['over_J']=[j/(L+S) for j in row['sym']['J_far']]
    row['E']['over_J']=[j/(L+S) for j in row['E']['J_far']]
    res['states'][name]=row; print(name,json.dumps(row),flush=True)
A=res['states']['rest_up']; B=res['states']['vortex_mix']
res['drag_ratio_E']=[ (a/(A['L']+A['S']))/(b/(B['L']+B['S'])) for a,b in zip(A['E']['J_far'],B['E']['J_far'])]
res['drag_ratio_sym']=[ (a/(A['L']+A['S']))/(b/(B['L']+B['S'])) for a,b in zip(A['sym']['J_far'],B['sym']['J_far'])]
print('drag ratio E',res['drag_ratio_E']); print('drag ratio sym',res['drag_ratio_sym'])
json.dump(res,open('farfield.json','w'),indent=1)
