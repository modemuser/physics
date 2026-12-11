# the lattice's band edge: w_e <= pi - m, so a body that falls from rest must turn back where N = N0 m/(pi-m); speed peaks at cos m where N = 2 m N0/pi.
import sys;sys.path.insert(0,'.')
from fall1d import *
F=Field(800.); m=0.3; x0=1500.
P=point(F,m,x0,60000,dt=0.5,rec=20.0)
r=P['N'][0]/P['N']
vv=v_walk(P['t'],P['y'],P['N'],win=1)
i=np.nanargmax(r)
print("N0=",P['N'][0]," max r reached:",r[i]," predicted (pi-m)/m =",(np.pi-m)/m," at t=",P['t'][i])
j=np.nanargmax(np.where(np.isfinite(vv),vv,-1)); print("peak speed",vv[j]," at r=",r[j]," predicted cos m =",np.cos(m)," at r = pi/(2m) =",np.pi/(2*m))
for rr in (2,4,5.236,7,9):
    k=np.argmax(r>rr); print("r=",rr,"v^2 walk",vv[k]**2,"law",v_lat2(m,r[k]),"Einstein",v_ein2(r[k]))
