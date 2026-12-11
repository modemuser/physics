from tick import *
np.set_printoptions(precision=4,suppress=True,linewidth=160)
Sd=[D2((L[a]-R[a])/2) for a in range(3)]
Cas=-(Sd[0]@Sd[0]+Sd[1]@Sd[1]+Sd[2]@Sd[2])
print("Cas eigs",np.round(np.linalg.eigvalsh((Cas+Cas.T)/2),6))
print("diag spin comm S8",[np.abs(s@S8-S8@s).max() for s in Sd],"Rev",[np.abs(s@Rev-Rev@s).max() for s in Sd])
# algebra check [Sd_x,Sd_y] = +-Sd_z
print(np.abs(Sd[0]@Sd[1]-Sd[1]@Sd[0]-Sd[2]).max(),np.abs(Sd[0]@Sd[1]-Sd[1]@Sd[0]+Sd[2]).max())
Sl=[D2(L[a]/2) for a in range(3)]
print("L-only comm S8",[np.abs(s@S8-S8@s).max() for s in Sl])
# S8 = +1 vector
w,v=np.linalg.eigh(S8); print("S8 +1 space",v[:,w>0].T)
print("Cas on ones",np.abs(Cas@np.ones(8)).max())
