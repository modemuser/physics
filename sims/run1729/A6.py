import sys,json
sys.path.insert(0,"<local-path>")
from lib import *
from vp import orbit_vecs
from sympy import factorint
C=sp.Matrix(C8); F8,G8,T8=bip(C8)
orb=orbit_vecs(T8,TH,30)
N=sp.zeros(8,8)
print('k, D_k=det(I+N_k C) , factorisation ; compare pocket dets 125,196,676,15987,2927521 at N=9,13,18,25,38 (k=1,5,10,17,30)')
for k in range(1,61):
    v=sp.Matrix(orb[(k-1)%30]); N+=v*v.T
    D=int((sp.eye(8)+N*C).det())
    if k<=31 or k in (45,53,60): print(k,D,factorint(D))
