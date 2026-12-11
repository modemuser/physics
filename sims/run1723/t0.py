import sys, time
sys.path.insert(0,'<local-path>')
t=time.time()
from lib23 import *
print('loaded',time.time()-t)
for nu in (2/3,2/9):
    sv=fam_sv_K(-nu); print(nu,sv, sv[1]/sv[0], sv[2]/sv[1], sv[2]/sv[0])
