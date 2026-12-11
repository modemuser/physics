import sys, json
sys.path.insert(0,'<local-path>')
from lib56 import *
rng=np.random.default_rng(1)
res={}
def cs(a,b):
    return cmpset(a,b)
mx=dict(BAh=0,BA=0,Vsq=0,Vlabels=0,Unet=0)
for _ in range(200):
    k=rng.uniform(-2.5,2.5,3)
    Ah=prod_order(k/2,(0,1,2)); Bh=prod_order(k/2,(2,1,0))  # check orders: A=F_zF_yF_x (x first)
    BA=lambda q: prod_order(q,(2,1,0))@prod_order(q,(0,1,2))  # x first then z.. then B(z first)
    ph=phases(BA(k/2)); tgt=[omnet(k)]*2+[-omnet(k)]*2
    mx['BAh']=max(mx['BAh'],cs(ph,tgt))
    ph=phases(BA(k)); tgt=[omnet(2*k)]*2+[-omnet(2*k)]*2
    mx['BA']=max(mx['BA'],cs(ph,tgt))
    V=Vst(k); ph=phases(V@V); th=theta(k); w=omnet(k)
    tgt=[0,0,0,0,2*w,-2*w,2*th,-2*th,2*(np.pi-th),-2*(np.pi-th)]
    # V^2 has 8 eigenvalues: 0,pi ->0 (x2: phases 0 twice), +-w -> +-2w, +-th ->+-2th, +-(pi-th)->+-2(pi-th)
    tgt=[0,0,2*w,-2*w,2*th,-2*th,2*(np.pi-th),-2*(np.pi-th)]
    mx['Vsq']=max(mx['Vsq'],cs(ph,tgt))
    # V* eigenphases = 0,pi,+-w,+-th,+-(pi-th)
    tgt=[0,np.pi,w,-w,th,-th,np.pi-th,-(np.pi-th)]
    mx['Vlabels']=max(mx['Vlabels'],cs(phases(V),tgt))
res['palindrome B(k/2)A(k/2) phases = +-oms(k) (2 each)']=mx['BAh']
res['palindrome B(k)A(k) phases = +-oms(2k)=+-2theta(k)']=mx['BA']
res['V*^2 phases = 0,0,+-2w,+-2th,+-2(pi-th)']=mx['Vsq']
res['V* labelled spectrum']=mx['Vlabels']
# is 2*(pi-th) = -2th mod 2pi: so V*^2 has -2th twice? 
k=np.array([.3,.5,.2]); th=theta(k)
res['2(pi-th)+2th mod 2pi']=float((2*(np.pi-th)+2*th)%(2*np.pi))
res['w(k) vs 2th(k/2)... & sample']=[omnet(k),2*theta(k/2)]
json.dump(res,open('res2.json','w'),indent=1)
for a,b in res.items(): print(a,b)
