import sys; sys.path.insert(0,'<local-path>')
from lib60 import *
# check position tick vs k-space at uniform m
N=64; m=0.3
rng=np.random.default_rng(1)
for mm in (0.0,0.3):
    err=0
    for j in (3,7,11):
        k=4*np.pi*j/N
        u=rng.normal(size=16)+1j*rng.normal(size=16)
        psi=u[:,None]*np.exp(1j*k*np.arange(N)/2)[None,:]
        out=tick16(psi,np.full(N,mm))
        ref=(Umx(k,mm)@u)[:,None]*np.exp(1j*k*np.arange(N)/2)[None,:]
        err=max(err,abs(out-ref).max())
    print('m',mm,'pos vs k-space err',err)
# 1D bands
for k in (0.2,0.6,1.5):
    m=0.25; ph=np.sort(np.angle(np.linalg.eigvals(Umx(k,m))))
    w=np.arccos(np.cos(m)*np.cos(k/2))
    print(k,'law w',w,'  phases',np.round(ph,4))
