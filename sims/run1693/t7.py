import sys; sys.path.insert(0,'<local-path>')
from lib93 import *
from t4 import tick_gen, C2
al=1/np.sqrt(5); k=np.array([0.31,-0.22,0.4,0.17])
for ui,u in (('e1',np.array([1,0,0,0],complex)),('e2',np.array([0,1,0,0],complex)),('v',np.array([1,1j,0,1])/np.sqrt(3))):
    U,S=tick_gen(C2(al),4,u,'T2')
    print(ui,np.round(np.sort(ph(U(k))),5), ' -k',np.round(np.sort(ph(U(-k))),5))
A=C2(al)(k); P=A(-k) if False else None
Af=C2(al); Bm=Af(-k).conj().T; Pm=Bm@Af(k)
print('palindrome phases/2:',np.round(np.angle(np.linalg.eigvals(Pm))/2,5))
print('det,trace',np.linalg.det(Pm),np.trace(Pm))
# 3D slice k4=0
k3=np.array([0.31,-0.22,0.4,0.0]); Pm=Af(-k3).conj().T@Af(k3); print('k4=0 pal phases/2',np.round(np.angle(np.linalg.eigvals(Pm))/2,5))
