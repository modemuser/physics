import sys, time
from lattice import Geometry, mean_steady
R=int(sys.argv[1]); a=float(sys.argv[2])
geo=Geometry(R,a,Omega=0.1/a*1.4)
o=mean_steady(geo,k=0.3)
print(R, geo.N, 'solve %.1fs'%o['seconds'])
