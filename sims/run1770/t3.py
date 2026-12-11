from tick import *
np.set_printoptions(precision=4,suppress=True,linewidth=160)
print("Mrot\n",Mrot)
print("Rp commute L",max(np.abs(L[a]@Rp[b]-Rp[b]@L[a]).max() for a in range(3) for b in range(3)))
print("Rp algebra",np.abs(Rp[0]@Rp[1]+Rp[2]).max(),np.abs(Rp[0]@Rp[1]-Rp[2]).max())
print("Cas eigs",np.round(np.linalg.eigvalsh((Cas+Cas.T)/2),6))
print("Sd comm S8",[np.abs(s@S8-S8@s).max() for s in Sdiag],"Rev",[np.abs(s@Rev-Rev@s).max() for s in Sdiag])
print("Cas ones",np.abs(Cas@np.ones(8)).max(), "[Sx,Sy]-Sz",np.abs(Sdiag[0]@Sdiag[1]-Sdiag[1]@Sdiag[0]-Sdiag[2]).max())
