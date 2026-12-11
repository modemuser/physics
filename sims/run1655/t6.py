from lib import *
rng=np.random.default_rng(5)
# test: both_same Sθ(h). Compare to shifted V* spectrum
for _ in range(3):
    k=rng.uniform(-1.5,1.5,3); t=0.4
    e=ev(VS(k,t,'both_same')); e0=ev(Rev@blk(Astar(k),Arev(k))@S8)
    print('k',k.round(2)); print(' S ',e); print(' V*',e0)
    # try: e = e0 + t (+ pi?) 
    w=np.arccos(np.prod(np.cos(k/2))); th=np.arccos(np.sqrt((1+np.prod(np.cos(k)))/2))
    print(' w,th',w,th,'  ',[ (sgn*th+ t) for sgn in (1,-1)])
