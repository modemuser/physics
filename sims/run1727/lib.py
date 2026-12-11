import sys, os, json, math, itertools
sys.path.insert(0,"<local-path>")
_cwd=os.getcwd(); os.chdir("<local-path>")
import common as cm
os.chdir(_cwd)
import numpy as np, sympy as sp
from fractions import Fraction as Fr
C=np.array(cm.Cm.tolist(),dtype=np.int64)
ORB=np.array([[int(x) for x in r] for r in cm.orb],dtype=np.int64)   # 30 x 8
T8=np.array(cm.T8.tolist(),dtype=np.int64)
MAT=np.array([[int(x) for x in r] for r in cm.MATTER],dtype=np.int64)
CI=np.array([cm.ci(r) for r in cm.MATTER])
MU=206.768283; TA=3477.2; MT=16.817
def vol(X,w=None):
    """det(C sum w rho rho^T) float for rows X"""
    X=np.asarray(X,dtype=float)
    if w is None: w=np.ones(len(X))
    N=(X.T*np.asarray(w,float))@X
    return float(np.linalg.det(C@N))
def vol_exact(X):
    X=sp.Matrix(np.asarray(X).tolist()); N=X.T*X
    return int((sp.Matrix(C.tolist())*N).det())
def pair(a,b): return a@C@b
