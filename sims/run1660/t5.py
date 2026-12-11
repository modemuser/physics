import sys, json; sys.path.insert(0,'<local-path>')
from lib60 import *
from t3 import r_dirac, run
for m0,k0 in ((0.1,0.2),(0.1,0.8),(0.5,0.8),(0.5,1.6),(0.5,2.4)):
    r=run(m0,k0,s=40); print(m0,k0,'R',round(r['R'],4),'Dirac',round(r['R_dirac'],4),'diff',round(r['R']-r['R_dirac'],4),' r diff',round(np.sqrt(r['R'])-np.sqrt(r['R_dirac']),4),flush=True)
