from lib import *
for t in [0.1,0.3]:
    print('theta',t)
    print(' net k=0',ev(Nth([0,0,0],t)),' V* k=0',ev(Vth([0,0,0],t)))
    print(' phases/ shifted by -(pi+t)?')
k=np.array([0.3,0.2,0.1]); t=0.3
e=np.angle(np.linalg.eigvals(Nth(k,t))*np.exp(-1j*(t+np.pi)*0)); print(np.sort(e))
print('E0 net',omnet(k), 'cos E=cos t cos E0 ->',np.arccos(np.cos(t)*np.cos(omnet(k))))
print('V* bands',np.sort(np.angle(np.linalg.eigvals(Vth(k,t)))))
print('V* t=0 bands',ev(Vth(k,0)))
