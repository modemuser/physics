from c44 import *
for k in ([0,0,0],[0.3,0.2,0.1]):
    U=U0(np.array(k,float)); ev=np.linalg.eigvals(U)
    print("k",k,"U-I max",abs(U-np.eye(16)).max(),"phases",np.round(np.sort(np.angle(ev)),4))
U=U0(np.zeros(3))
print("K U(0) - U(0)^T K",abs(Kr@U-U.T@Kr).max(),"[K,U(0)]",abs(Kr@U-U@Kr).max())
# at k=0: is U(0) K-commuting? decomposition
print("U(0) eigen multiplicities:", {round(a,4):int(c) for a,c in zip(*np.unique(np.round(np.angle(np.linalg.eigvals(U)),4),return_counts=True))})
print("VL(0)",np.round(VL(np.zeros(3)),3)[:4])
