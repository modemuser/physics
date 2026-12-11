import sys; sys.path.insert(0,'<local-path>')
from lib60 import *
N=1024; m=0.25; k0=0.8
psi=make_packet(N,N/4,k0,12,m)   # x in cubes: x0=N/4 grid -> N/2 cubes... 
xs=np.arange(N)/2.0
def cen(p): r=(abs(p)**2).sum(0); return (r*xs).sum()
print('cen0',cen(psi), 'N cubes',N/2)
mx=np.full(N,m)
c0=cen(psi)
for t in range(1,41):
    psi=tick16(psi,mx)
    if t%10==0: print(t,cen(psi),(cen(psi)-c0)/t, 'v pred',0.25*k0/np.arccos(np.cos(m)*np.cos(k0/2))*np.sin(k0/2)/np.sin(k0/2)*np.sin(k0/2)/ (np.sin(np.arccos(np.cos(m)*np.cos(k0/2)))) *0.5*np.cos(m)*0.5, 'norm',(abs(psi)**2).sum())
