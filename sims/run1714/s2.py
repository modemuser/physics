import sympy as sp
x,y,z=sp.symbols('x y z')  # cos k_a
C2=(1+x)*(1+y)*(1+z)/8; S2=(1-x)*(1-y)*(1-z)/8
V1=((1+y)*(1+z)*(1-x)+(1+x)*(1+z)*(1-y)+(1+x)*(1+y)*(1-z))/8
V2=((1+x)*(1-y)*(1-z)+(1+y)*(1-x)*(1-z)+(1+z)*(1-x)*(1-y))/8
cosPhi=sp.expand(C2-S2+V2-V1); print('cos Phi =',sp.factor(cosPhi),' ; expanded',cosPhi)
cph=sp.expand((1+cosPhi)/2); print('cos^2(Phi/2)=',sp.factor(cph))
