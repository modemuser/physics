import sys; sys.path.insert(0,'<local-path>')
from C3 import shifted
import numpy as np
for P in (45,60):
    w0,b=shifted(0.05,np.pi,P)
    print('g=pi P=%d K=0.05 phase %.5f phase/cK %.5f weight %.3f'%(P,b[0],b[0]/0.025,b[1])); sys.stdout.flush()
