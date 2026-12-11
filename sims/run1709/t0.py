from libA import *
print('geometry check',check_geom())
rng=np.random.default_rng(0); m=0
for _ in range(50):
    k=rng.uniform(-3,3,4); ev=np.linalg.eigvals(U1(k)); w=w1(k)
    m=max(m,min(abs(ev-np.exp(1j*w))),min(abs(ev-np.exp(-1j*w))))
print('single walker cos w law err',m)
K=0.02
for name,k in [('z',[0,0,K,0]),('111',[K/3**.5]*3+[0.0]),('y',[0,0,0,K]),('gen4',list(np.array([.3,-.5,.7,.4])/np.linalg.norm([.3,-.5,.7,.4])*K))]:
    ph=np.angle(np.linalg.eigvals(U1(k)))
    print(name,np.round(np.sort(ph)/K/C,3))
