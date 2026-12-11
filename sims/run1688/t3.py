from lib88 import *
J,info=sector_J(Vst)
print(json.dumps(info,indent=0))
print('hermitian',max(np.abs(j-j.conj().T).max() for j in J))
c=J[0]@J[1]-J[1]@J[0]-1j*J[2]; print('comm',np.abs(c).max())
print('J2 eig',np.round(np.linalg.eigvalsh(sum(j@j for j in J)),4))
