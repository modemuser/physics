from libB import *
import sys
sys.path.insert(0,'<local-path>')
from lib88 import Unet
S4=frame12(); rng=np.random.default_rng(3)
k=rng.normal(size=3)*0.4
e1=np.sort(np.angle(np.linalg.eigvals(Unet(k)))); e2=np.sort(np.angle(np.linalg.eigvals(Up(S4@k))))
print('lib88 Unet vs Up(k.s) eigenphases diff',np.abs(e1-e2).max())
for nu in (0.0,0.3,1.0):
    p=S4@k+nu; w=np.arccos(np.mean(np.cos(p)))
    ev=np.angle(np.linalg.eigvals(Up(p)))
    print('nu',nu,'moving phase +-w:',round(w,6),' eigenphases:',np.round(np.sort(ev),4))
