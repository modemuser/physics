import sys; sys.path.insert(0,'<local-path>')
from sect import *
from t4 import tick_gen, C2
from t5 import C2R
import json
al=1/np.sqrt(5)
for name,(U,S) in (('C2',tick_gen(C2(al),4,np.array([1,0,0,0],complex),'T2')),('C2R',tick_gen(C2R(al),8,np.eye(8)[0],'T2'))):
    for sec in sectors(U):
        print(name,'eps',sec['eps'],'dim',sec['dim'],json.dumps(helicity_table(sec),default=str))
