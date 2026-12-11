import sympy as sp
p11,p12,p21,p22,q11,q12,q21,q22,l=sp.symbols('p11 p12 p21 p22 q11 q12 q21 q22 l')
M=sp.Matrix([[p11,0,0,-p12],[p21,0,0,-p22],[0,-q12,q11,0],[0,-q22,q21,0]])
cp=sp.factor((l*sp.eye(4)-M).det()); print(sp.collect(sp.expand(cp),l))
