import numpy as np
w=np.exp(2j*np.pi/3)
def events(th,d):
    u=np.exp(1j*d); a=np.cos(th); b=np.sin(th)
    def H(i,j):
        M=np.eye(3,dtype=complex)
        M[i,i]=a; M[j,j]=-a; M[i,j]=b*np.conj(u); M[j,i]=b*u
        return M
    return H(0,1),H(1,2),H(2,0)
rng=np.random.default_rng(1)
P=np.zeros((3,3));
for j in range(3): P[(j+1)%3,j]=1
worst=0
for _ in range(200):
    th=rng.uniform(0,np.pi); d=rng.uniform(-3,3); u=np.exp(1j*d)
    Hs=events(th,d); M=sum(Hs)
    for H in Hs: worst=max(worst,abs(H@H-np.eye(3)).max())
    worst=max(worst,abs(M-(np.eye(3)+np.sin(th)*(u*P+np.conj(u)*P.T))).max())
    A=2*np.sin(th)
    sig=[1+A*np.cos(d+2*np.pi*j/3) for j in range(3)]
    for j in range(3):
        v=np.array([1,w**(2*j),w**(4*j)])
        worst=max(worst,abs(M@v-sig[j]*v).max())
    Q=sum(s*s for s in sig)/sum(sig)**2
    worst=max(worst,abs(Q-(1+2*np.sin(th)**2)/3))
print("max defect over 200 random (theta,delta):",worst)
# A=sqrt2
for d in [2/9,np.pi/12,0.3,1.0]:
    sig=[1+np.sqrt(2)*np.cos(d+2*np.pi*j/3) for j in range(3)]
    print(d,sig,sum(sig),sum(s*s for s in sig), "min sigma", min(sig))
