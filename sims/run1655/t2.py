from lib import *
n=np.array([1,2,3.])/np.sqrt(14)
for nu in [0,0.05,0.1]:
  for kk in [0.02,0.05,0.1]:
    k=kk*n; e=ev(Vnu(k,nu)); 
    print(nu,kk,e)
    w=np.arccos(np.prod(np.cos(k/2))*np.cos(nu)); th=np.arccos(np.sqrt((1+np.prod(np.cos(k)))/2) )
    print('   w_cosnu',w,'theta',th)
