import numpy as np
# K K=-1 ; U0=1-2P commuting with K ; rotation addition; dealt words; clock
K=np.array([[0,-1],[1,0.]]); U0=np.eye(2)
def R(m): return np.cos(m)*np.eye(2)-np.sin(m)*K
print("R(a)R(b)-R(a+b):",abs(R(.3)@R(.5)-R(.8)).max(), " R^7-R(7m):",abs(np.linalg.matrix_power(R(.3),7)-R(2.1)).max())
# 4x4 with U0 = diag(1,1,-1,-1) commuting with K=blockdiag(J,J)
Z=np.diag([1,1,-1,-1.]); K4=np.kron(np.eye(2),K); 
def R4(m): return np.cos(m)*np.eye(4)-np.sin(m)*K4
rng=np.random.default_rng(0); worst=0
for _ in range(100):
    n=int(rng.integers(5,40)); word=rng.random(n)<0.4; p=word.sum(); m=rng.uniform(0,1)
    T=np.eye(4)
    for b in word: T=(R4(m)@Z if b else Z)@T
    worst=max(worst,abs(T-R4(p*m)@np.linalg.matrix_power(Z,n)).max())
print("dealt word defect:",worst)
# clock: omega_j = N(U) m sigma_j, ratios
al=lambda U:(1-U/2)/2; om=lambda U:(1+U/2)/2; N=lambda U:al(U)/om(U)
d=2/9; sig=[1+np.sqrt(2)*np.cos(d+2*np.pi*j/3) for j in range(3)]
for U in [0,0.1,0.5,1.0]:
    w=[N(U)*0.07*s for s in sig]; print(U,w[1]/w[2],sig[1]/sig[2], (sum(x**2 for x in w))/sum(w)**2)
h=1e-6
for j in range(3):
    f=lambda U:np.log(N(U)*0.07*sig[j]); print("dln/dU at 0",j,(f(h)-f(-h))/(2*h), -1/(4*al(0)*om(0)))
