import sys
sys.path.insert(0,'<local-path>')
from lib88 import *
import numpy as np, json, itertools
def fold(p): return (np.asarray(p)+np.pi)%(2*np.pi)-np.pi
def u_unit(n): n=np.asarray(n,float); return n/np.linalg.norm(n)
def sym_basis(n=8):
    """orthonormal basis of Sym^2 (columns) in the n*n space; and Alt"""
    S=[];A=[]
    for i in range(n):
        for j in range(i,n):
            v=np.zeros(n*n); 
            if i==j: v[i*n+i]=1
            else: v[i*n+j]=v[j*n+i]=1/np.sqrt(2)
            S.append(v)
            if i<j:
                w=np.zeros(n*n); w[i*n+j]=1/np.sqrt(2); w[j*n+i]=-1/np.sqrt(2); A.append(w)
    return np.array(S).T, np.array(A).T
def speed_list(M,K,tol=1e-9):
    """eigenphases (folded to (-pi/2,pi/2] by pi-shift for display) / K, sorted, with multiplicity"""
    ph=np.angle(np.linalg.eigvals(M))
    return ph
