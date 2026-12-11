from lib92 import *
import t4_alltrn as T
rng=np.random.default_rng(2)
out={}
Vs=tickV(lambda k:A3(k,1.0,'i'))
for nm,U in (('Vstar',Vs),('iii_b_L1',T.make_tick(1,'b',0.5,'S8')[0]),('iii_a_L1',T.make_tick(1,'a',0.5,'S8')[0]),('L2_b_uniform',T.make_tick(2,'b',0.25,'uniform')[0])):
    m=0
    for _ in range(4):
        k=rng.uniform(-2,2,3); m=max(m,cmpset(np.angle(np.linalg.eigvals(U(k))),np.angle(np.linalg.eigvals(U(-k)))))
    out[nm]=float(m); print(nm,'max mismatch of spectrum under k->-k',m)
# weights of omega_s band on the hands at small k
for K in (0.02,0.2,1.0):
    k=K*np.array([1,2,3.])/np.sqrt(14)
    q=k/2; c=np.cos(q); s=np.sin(q); cp=np.prod(c)-np.prod(s); cm=np.prod(c)+np.prod(s)
    ev,V=np.linalg.eig(Vs(k)); ph=np.angle(ev)
    Dk=blk(A3(k,1.0,'i'),A3(-k,1.0,'i').conj().T); de,dV=np.linalg.eig(Dk); dph=np.angle(de)
    P={}
    for nm,t in (('+phi+',np.arccos(cp)),('+phi-',np.arccos(cm))):
        idx=[i for i in range(8) if abs(np.angle(np.exp(1j*(dph[i]-t))))<1e-8]; Q,_=np.linalg.qr(dV[:,idx]); P[nm]=Q@Q.conj().T
    om=np.arccos(np.prod(c)); i=int(np.argmin(abs(np.angle(np.exp(1j*(ph-om))))));v=V[:,i]/np.linalg.norm(V[:,i])
    print('K',K,'weights of +omega_s band on +phi+ (left hand) and +phi- (mirror hand):',[round(float(np.real(v.conj()@P[n]@v)),4) for n in P])
    out['w%g'%K]=[float(np.real(v.conj()@P[n]@v)) for n in P]
json.dump(out,open('res5.json','w'))
