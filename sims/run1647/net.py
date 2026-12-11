import numpy as np, itertools
L = list(itertools.product([1,-1],repeat=3))   # t_j=+1 : plus sign (false)
idx = {t:i for i,t in enumerate(L)}
def H(j):
    M = np.zeros((8,8))
    for t in L:
        for s in L:
            if all(s[m]==t[m] for m in range(3) if m!=j):
                M[idx[s],idx[t]] = (-1 if (s[j]==-1 and t[j]==-1) else 1)/np.sqrt(2)
    return M
def F(j):
    M = np.zeros((8,8))
    for t in L:
        s = list(t); s[j] = -s[j]; M[idx[tuple(s)],idx[t]] = 1
    return M
def Dsh(j,k):  # phase of step before flip: link t moves t_j/2 along j
    return np.diag([np.exp(1j*k[j]*t[j]/2) for t in L])
def G(j,k): return F(j) @ Dsh(j,k)
Hs=[H(j) for j in range(3)]; Fs=[F(j) for j in range(3)]
W8 = Hs[0]@Hs[1]@Hs[2]              # = W/sqrt8
Dnor = np.diag([1.0 if t==(1,1,1) else -1.0 for t in L])
S8 = np.ones((8,8))/4 - np.eye(8)
Rev = Fs[0]@Fs[1]@Fs[2]
def Gall(k): return G(0,k)@G(1,k)@G(2,k)
# basis
f = [t for t in L if t[0]*t[1]*t[2]==1]; b=[t for t in L if t[0]*t[1]*t[2]==-1]
def basis():
    B=[]
    B.append(np.ones(8)/np.sqrt(8))
    u1=np.array([1.0 if t in f else -1.0 for t in L])/np.sqrt(8); B.append(u1)
    for a in range(3):
        v=np.zeros(8)
        for t in f: v[idx[t]]=t[a]/2
        B.append(v)
    for a in range(3):
        v=np.zeros(8)
        for t in b: v[idx[t]]=-t[a]/2
        B.append(v)
    return np.array(B).T   # columns: u0,u1,Jf(3),Jb(3)
Q = basis()
