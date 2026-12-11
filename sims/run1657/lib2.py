import sys; sys.path.insert(0,'<local-path>')
import pickle, numpy as np
from t1 import VL,VR,ks,AR
from lib import *
res=pickle.load(open('<local-path>','rb'))
def nrm(X):
    X=X/np.linalg.norm(X)*np.sqrt(8); i=np.argmax(np.abs(X)); X=X*np.exp(-1j*np.angle(X.flat[i])); return X.real
T1=nrm(res[('+','Vinv',False)][0]); T2=nrm(res[('-','V',False)][0])
Z=np.zeros((8,8))
def U0(k): return np.block([[VL(k),Z],[Z,VR(k)]])
def swapW(W):
    return np.block([[Z,W.conj().T],[W,Z]]).astype(complex)
def Mm(X,m):
    return np.cos(m)*np.eye(16)-1j*np.sin(m)*X
def Um(k,X,m): return Mm(X,m)@U0(k)
C4=np.diag([1,-1,-1,-1.]); C8=np.kron(np.eye(2),C4)
