import sys; sys.argv=['x','vstar','4','0.4','0.05','4']
exec(open('B3.py').read().split("np.savez")[0])
from Bgate import *
# full dense two-body sym space at N=4
B=[]
for (a,b) in idx:
    v=np.zeros(64)
    if a==b: v[a*8+a]=1
    else: v[a*8+b]=v[b*8+a]=1/np.sqrt(2)
    B.append(v)
B=np.array(B)
nq=len(Q); dim=nq*64
PS=B.T@B
U0s=[np.kron(Uw(K/2+q),Uw(K/2-q)) for q in Q]
g=1.3; Delta64=(np.exp(-1j*g)-1)*PS
M=np.zeros((dim,dim),complex)
for i in range(nq):
    M[i*64:(i+1)*64,i*64:(i+1)*64]+=U0s[i]
    for j in range(nq):
        M[i*64:(i+1)*64,j*64:(j+1)*64]+=Delta64@U0s[j]/nq
print('unitary',np.abs(M.conj().T@M-np.eye(dim)).max())
z=zs[1]
P0=np.zeros((dim,36),complex)
for i in range(nq): P0[i*64:(i+1)*64,:]=B.T/np.sqrt(nq)
Rb=P0.conj().T@np.linalg.inv(z*np.eye(dim)-M)@P0
Delta=(np.exp(-1j*g)-1)*np.eye(36)
print(np.abs(Rb-Rfull(Pi[1],z,Delta)).max(), np.abs(Rb).max())
