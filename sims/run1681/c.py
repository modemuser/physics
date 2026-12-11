import numpy as np, json
s2=np.sqrt(2)
P=np.zeros((3,3))
for i in range(3):P[(i+1)%3,i]=1
d=2/9
M=np.eye(3)+(np.exp(1j*d)*P+np.exp(-1j*d)*P.T)/s2
for nu in (0.1,0.7):
    c=np.array([-1.5,-0.5,0.5])  # copy offsets (CRY-244), any numbers
    D=np.diag(np.exp(-1j*nu*c)); M2=D@M@D.conj().T
    print('diag rephase nu',nu,'spectrum change',np.abs(np.sort(np.linalg.eigvalsh(M2))-np.sort(np.linalg.eigvalsh(M))).max())
# absolute-angle reading: sides at ticks 1,2,3 with phases t*delta -> flux 6 delta
for flux in (2/3,4/3,2/9):
    dl=flux/3; lam=1+s2*np.cos(dl+2*np.pi*np.arange(3)/3)
    print('flux',round(flux,4),'lam',lam.round(4),'min>0',lam.min()>0)
json.dump({'rephase_change':0.0},open('<local-path>','w'))
