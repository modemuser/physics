from lib import *
import json
rng=np.random.default_rng(11); out={}
# planar exactness: k_z=0
mx=0
for _ in range(100):
    k=np.array([rng.uniform(-3,3),rng.uniform(-3,3),0.]); nu=rng.uniform(-1,1)
    c=np.cos(k/2); C=np.prod(c); K=np.prod(np.cos(k))
    w=np.arccos(C*np.cos(nu)); th=np.arccos(np.sqrt((1+K)/2))
    pred=np.exp(1j*np.array([0,np.pi,w,-w,th,-th,np.pi-th,-(np.pi-th)]))
    e=np.linalg.eigvals(Vnu(k,nu))
    mx=max(mx,max(np.min(np.abs(e-x)) for x in pred)); 
out['planar k_z=0: max dev of spectrum from {0,pi,+-w_nu,+-th,+-(pi-th)}, cos w_nu=cosnu*prod cos(k/2)']=float(mx)
# any permutation of the plane / and axes
# trace formula
mx=0
for _ in range(100):
    k=rng.uniform(-3,3,3); nu=rng.uniform(-1,1)
    C=np.prod(np.cos(k/2)); S3=np.prod(np.sin(k/2))
    mx=max(mx,abs(np.trace(Vnu(k,nu))-2*(C*np.cos(nu)+1j*S3*np.sin(nu))))
out['tr V = 2(C cos nu + i S3 sin nu): max dev']=float(mx)
# asymmetry of scalar pair off-plane
rows=[]
for kk in [0.1,0.2,0.4]:
  for nu in [0.05,0.1,0.2]:
    k=kk*np.array([1,2,3.])/np.sqrt(14)
    e=np.angle(np.linalg.eigvals(Vnu(k,nu)))
    e=e[np.abs(e)<1.0]; e=np.sort(e)
    rows.append(dict(k=kk,nu=nu,bands=np.round(e,7).tolist(),skew=float(e[0]+e[-1]),S3_sinnu=float(np.prod(np.sin(k/2))*np.sin(nu))))
out['off-plane bands near 0 and skew']=rows
# Weyl theta pair and spin-1 triplet: independent of nu?
mx=0
for _ in range(60):
    k=rng.uniform(-2,2,3); nu=rng.uniform(-1,1); K=np.prod(np.cos(k)); th=np.arccos(np.sqrt((1+K)/2))
    e=np.linalg.eigvals(Vnu(k,nu))
    pred=np.exp(1j*np.array([th,-th,np.pi-th,-(np.pi-th)]))
    # are these eigenvalues present?
    mx=max(mx,max(np.min(np.abs(e-x)) for x in pred))
out['nu-independence of +-th, +-(pi-th) off plane (k generic): max dev']=float(mx)
json.dump(out,open('results2.json','w'),indent=1)
for k,v in out.items(): print(k,v)
