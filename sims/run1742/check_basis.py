import sys,io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    sys.path.insert(0,'<local-path>'); import lib23 as L
import numpy as np
np.set_printoptions(precision=5,suppress=True,linewidth=150)
ii=L.ii
def blk(kap): return L.Kmat(kap)[np.ix_(ii,ii)]
for kap in (0.0,-0.3,-2/3):
    print('kappa',kap,'sv',np.linalg.svd(blk(kap),compute_uv=False))
# do the K(kappa) commute / share singular vectors?
A=blk(-2/3);B=blk(-0.3);C0=blk(0.0)
print('commutator |[K(-2/3),K(-0.3)]|',np.abs(A@B-B@A).max(),' |[K(-2/3),K(0)]|',np.abs(A@C0-C0@A).max())
print('K normal? |K K^+ - K^+ K| at -2/3:',np.abs(A@A.conj().T-A.conj().T@A).max())
for K in (A,B,C0):
    print('|K| entries abs'); print(np.abs(K))
Ua,sa,Va=np.linalg.svd(A); Ub,sb,Vb=np.linalg.svd(B)
print('|Ua^+ Ub| (left singular vectors of K(-2/3) vs K(-0.3)):'); print(np.abs(Ua.conj().T@Ub))
print('|Va Vb^+|:'); print(np.abs(Va@Vb.conj().T))
# eigenvalues and Fourier basis
F=np.fft.fft(np.eye(3))/np.sqrt(3)
print('K in Fourier basis (abs) at -2/3:'); print(np.abs(F.conj().T@A@F))
print('K in Fourier basis (abs) at 0:'); print(np.abs(F.conj().T@C0@F))
