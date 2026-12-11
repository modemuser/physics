import sys; sys.argv=['x','vstar','4','0.4','0.05','6']
exec(open('B3.py').read().split("np.savez")[0])
# brute force
B=[]
for (a,b) in idx:
    v=np.zeros(64)
    if a==b: v[a*8+a]=1
    else: v[a*8+b]=v[b*8+a]=1/np.sqrt(2)
    B.append(v)
B=np.array(B)   # 36 x 64
Pb=np.zeros((nphi,36,36),complex)
for q in Q:
    U0=np.kron(Uw(K/2+q),Uw(K/2-q))
    for iz,z in enumerate(zs):
        Pb[iz]+=B@np.linalg.inv(z*np.eye(64)-U0)@B.T
Pb/=N**3
print('max diff',np.abs(Pb-Pi).max(), np.abs(Pb).max())
