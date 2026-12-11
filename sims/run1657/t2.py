import sys; sys.path.insert(0,'<local-path>')
from t1 import VL,VR,ks
from lib import *
import numpy as np
# search X A = B X
def search(Afun,Bfun,conj=False):
    As=[Afun(k) for k in ks]; Bs=[Bfun(k) for k in ks]
    N,s=nullspace(As,Bs,conj)
    return N
res={}
inv=lambda f: (lambda k: np.linalg.inv(f(k)))
dag=inv
for sname,s in (('+',1),('-',-1)):
  for iname,tr in (('V',lambda f:f),('Vinv',inv)):
    for conj in (False,True):
        N=search(VL, (lambda k,s=s,tr=tr: tr(VR)(s*k)), conj)
        print('L(k) -> R(%sk) %s conj=%s: dim %d'%(sname,iname,conj,len(N)))
        res[(sname,iname,conj)]=N
import pickle; pickle.dump(res,open('<local-path>','wb'))
