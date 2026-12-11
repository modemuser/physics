from B5 import *
K=0.2; eps=0.005
pair=Pair(S4,np.array([0,0,K/2]),np.array([0,0,K/2]),0,0,M=1024)
ph=-0.0995; z=(1+eps)*np.exp(1j*ph); P=B.T@pair.Pi(z)@B
w,V=np.linalg.eig(P)
order=np.argsort(-abs(w))
print('Pi eigenvalues (largest 6):',np.round(w[order][:6],3), ' z*Pi:',np.round((z*w)[order][:6],3))
for g in (0.1,0.2,0.5):
    Delta=np.exp(-1j*g)-1; Mm=np.eye(36)-Delta*(z*P-np.eye(36)); em=np.linalg.eigvals(Mm)
    print('g',g,'eig M smallest |.|',np.round(np.sort(abs(em))[:5],4),' sv min',np.round(np.linalg.svd(Mm,compute_uv=False)[-3:],4))
# the weights: is Pi nearly rank-4 with pole? check Pi at eps 0.01
z2=(1.01)*np.exp(1j*ph); P2=B.T@pair.Pi(z2)@B; print('eig at eps .01',np.round(np.sort(abs(np.linalg.eigvals(P2)))[::-1][:5],3))
