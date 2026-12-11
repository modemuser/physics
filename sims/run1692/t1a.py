from lib92 import *
np.set_printoptions(precision=5,suppress=True,linewidth=170)
out={}
# exactness of the map
err=[]
for a in range(3):
    err.append(np.abs(toq(fl(a))-1j*L[a]).max()); err.append(np.abs(toq(frT(a))-1j*R[a]).max())
    err.append(np.abs(toq(fl(a)@frT(a))-(1j*L[a])@(1j*R[a])).max())
    err.append(np.abs(toq(fl(a)@frT(a))-Ea[a]).max())
print('map errors L,R,E',max(err))
rng=np.random.default_rng(3)
k=rng.uniform(-2,2,3)
Av=A3(k,1.0,'i')
Aref=expm(-0.5*k[2]*L[2])@expm(-0.5*k[1]*L[1])@expm(-0.5*k[0]*L[0])
print('A(k)=F F F vs map',np.abs(Av-Aref).max())
Wk=Wq(k/2)
print('A = W(k/2)(x)1 :',np.abs(fromq(Av)-np.kron(Wk,I2)).max())
# the net's move
print('net E: exp(i k E/2)',np.abs(expm(1j*k[0]/2*Ea[0])-expm(1j*k[0]/2*toq(fl(0)@frT(0)))).max())
out['map_err']=float(max(err))
json.dump(out,open('res1a.json','w'))
