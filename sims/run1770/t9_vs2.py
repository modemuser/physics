import sympy as sp, numpy as np
from bands import *
for k,lab in [([0.9,0.5,1.3],"generic"),([0.9,0,0],"axis x"),([0.9,0.9,0],"face diag"),([0.9,0.9,0.9],"body diag")]:
    V=Vs(k); table(k,M=V@V,label="Vs^2 "+lab)
# exact nullities of V^2 bands at rational points
exec(open('t6_exact_multiplicities.py').read().split("pts=")[0])
p1,p2,p3=(sp.Rational(3,5),sp.Rational(4,5)),(sp.Rational(5,13),sp.Rational(12,13)),(sp.Rational(8,17),sp.Rational(15,17)); one=(1,0)
allc={"generic":(p1,p2,p3),"axis x":(p1,one,one),"face diag xy":(p1,p1,one),"body diag":(p1,p1,p1)}
I8=sp.eye(8)
print("\nEXACT: V^2 eigenvalue 1 (static pair) nullity, V^2+V^-2 = W^2-2; band e^{2i th}: W^2-2 = 2cos(2th)=2Pi ; e^{2i om}: 2cos(2om)=2(2C^2-1)")
for name,cs in allc.items():
    V=Vs(cs); W=V+V.T; V2=V*V
    C=cs[0][0]*cs[1][0]*cs[2][0]; Pi=sp.Integer(1)
    for a in range(3): Pi*=(cs[a][0]**2-cs[a][1]**2)
    W2=V2+V2.T
    print(f"{name:12s} ker(V^2-1)={8-(V2-I8).rank()}  ker(V^2+V^-2-2Pi)[e^(+-2i th)]={8-(W2-2*Pi*I8).rank()}  ker(V^2+V^-2-2cos2om)={8-(W2-2*(2*C**2-1)*I8).rank()}")
