import numpy as np
def Rfull(Pi_z,z,Delta):
    n=Pi_z.shape[0]; I=np.eye(n)
    return Pi_z+Pi_z@Delta@np.linalg.inv(I-(z*Pi_z-I)@Delta)@(z*Pi_z-I)
def rho(Pi,phis,eps,Delta,n=36):
    out=[]
    for iz,phi in enumerate(phis):
        z=(1+eps)*np.exp(1j*phi)
        R=Rfull(Pi[iz],z,Delta)
        out.append((2*z*np.trace(R)-n).real/(2*np.pi))
    return np.array(out)
def smin(Pi,phis,eps,Delta):
    n=Pi.shape[1]; I=np.eye(n); out=[]
    for iz,phi in enumerate(phis):
        z=(1+eps)*np.exp(1j*phi)
        M=I-(z*Pi[iz]-I)@Delta
        out.append(np.linalg.svd(M,compute_uv=False)[-1])
    return np.array(out)
