from lib import *
k=np.array([0.7,0.4,0.0]); 
for nu in [0,0.3]:
    p=np.poly(Vnu(k,nu)); print('nu',nu); print(np.round(p,6))
k=np.array([0.7,0.4,0.9])
for nu in [0,0.3,0.6]:
    p=np.poly(Vnu(k,nu)); print('nu',nu); print(np.round(p,6))
