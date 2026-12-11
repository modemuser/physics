from lib2 import *
from t10 import invertible_dim, kk
import itertools
X1=swapW(T1); X2=swapW(T2)
m=0.3
def modes(Uf,name):
    print('--',name)
    for gname,s in (('k->k',1),('k->-k',-1)):
        for tr,trn in ((lambda M:M,'U'),(lambda M:np.linalg.inv(M),'U^-1')):
            for conj in (False,True):
                As=[Uf(k) for k in kk]; Bs=[tr(Uf(s*k)) for k in kk]
                d,inv=invertible_dim(As,Bs,conj)
                print('  Z U(k) Z^-1 = %s(%s)%s : dim %d invertible %s'%(trn,gname,' (Z antilinear)' if conj else '',d,inv))
modes(VL,'V_L')
modes(U0,'U0=V_L+V_R')
modes(lambda k: Um(k,X1,m),'U_m, X=swap(T1)')
modes(lambda k: Um(k,X2,m),'U_m, X=swap(T2)')
