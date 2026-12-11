from lib1659 import *
rng=np.random.default_rng(5)
ks=[rng.uniform(-2.5,2.5,3) for _ in range(5)]
print('VL real:',max(abs(VL(k).imag).max() for k in ks),'VR real',max(abs(VR(k).imag).max() for k in ks))
print('T1: VR=T1 VL^-1 T1^-1',max(abs(T1@np.linalg.inv(VL(k))@np.linalg.inv(T1)-VR(k)).max() for k in ks))
print('T2: VR(k)=T2 VL(-k) T2^-1',max(abs(T2@VL(-k)@np.linalg.inv(T2)-VR(k)).max() for k in ks))
print('T1 orth',abs(T1@T1.T-np.eye(8)).max(),'T2 orth',abs(T2@T2.T-np.eye(8)).max(), 'T1 sym?',abs(T1-T1.T).max())
print('conj VR(-p) = T2 VL(p) T2^-1 ?', max(abs(np.conj(VR(-k))-T2@VL(k)@np.linalg.inv(T2)).max() for k in ks))
print('conj VL(-p) = T2^-1 VR(p) T2 ?', max(abs(np.conj(VL(-k))-np.linalg.inv(T2)@VR(k)@T2).max() for k in ks))
print('VR^-T = VR', max(abs(np.linalg.inv(VR(k)).T-VR(k)).max() for k in ks))
# spectra
for k in ks[:2]:
    b=bandlabels(k); print(cmpset(phs(VL(k)),list(b.values())), cmpset(phs(VR(k)),list(b.values())))
# product spectra
k1,k2=ks[0],ks[1]
W=np.kron(VL(k1),VR(k2)); pa=[a+b for a in bandlabels(k1).values() for b in bandlabels(k2).values()]
print('LxR spectrum = sums', cmpset(phs(W),pa))
W2=np.kron(VL(k1),np.linalg.inv(VR(k2)));print('LxR^-1 spectrum = sums',cmpset(phs(W2),pa))
# equivalences as unitary maps
print('LxR^-1 ~ LxL: ',abs(np.kron(np.eye(8),T1)@W2@np.kron(np.eye(8),T1.T)-np.kron(VL(k1),VL(k2))).max())
print('LxR ~ L x L^-1:',abs(np.kron(np.eye(8),T1)@np.kron(VL(k1),np.linalg.inv(VL(k2)))@np.kron(np.eye(8),T1.T)-W).max())
print('Lx conj(L(-p)) ~ LxR(p):',abs(np.kron(np.eye(8),T2)@np.kron(VL(k1),np.conj(VL(-k2)))@np.kron(np.eye(8),T2.T)-np.kron(VL(k1),VR(k2))).max() if False else '')
print('LxL(-p) vs LxR(p) via T2: ',abs(np.kron(np.eye(8),T2)@np.kron(VL(k1),VL(-k2))@np.kron(np.eye(8),T2.T)-W).max())
