import sys, json; sys.path.insert(0,'<local-path>')
from lib60 import *
N=2048; m0=0.3; d=80.0; a=N//2-int(d); b=N//2+int(d)
mx=np.full(N,m0); mx[a:b]=0.0
out={}
for k0 in (0.3,0.5,0.7,0.9):   # omega=k0/2 : 0.15,0.25 (<m0), 0.35,0.45 (>m0)
    psi=make_packet(N,N/4.0,k0,10.0,0.0)     # massless packet at centre (x0 cubes = N/4 -> grid N/2)
    # keep only inside slab (packet width small vs slab)
    inside=[]
    for t in range(1801):
        if t%300==0: inside.append(float((abs(psi[:,a:b])**2).sum()/(abs(psi)**2).sum()))
        psi=tick16(psi,mx)
    out[k0]=inside; print('k0',k0,'omega',k0/2,'(m0=0.3) fraction in slab at t=0,300,..:',np.round(inside,4),flush=True)
json.dump(out,open('t10.json','w'))
