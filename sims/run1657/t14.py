from lib2 import *
from t10 import kk
X1=swapW(T1)
S8c=S8.astype(complex); S16=np.block([[S8c,Z],[Z,S8c]]); Y=np.diag(np.r_[np.ones(8),-np.ones(8)]).astype(complex)
basis={'S':S16,'SX':S16@X1,'SY':S16@Y,'SYX':S16@Y@X1}
for m in (0.0,0.3,0.7):
    N,s=nullspace([Um(k,X1,m) for k in kk],[np.linalg.inv(Um(-k,X1,m)) for k in kk],False,1e-7)
    print('m',m,'dim',len(N))
    Zr=N[0]; 
    A=np.array([b.flatten() for b in basis.values()]).T
    c,res,_,_=np.linalg.lstsq(A,Zr.flatten(),rcond=None)
    fit=np.abs(A@c-Zr.flatten()).max()
    c=c/c[np.argmax(abs(c))]
    print('  coeffs',dict(zip(basis,np.round(c,4))),'fit err',fit)
