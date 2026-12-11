import sympy as sp
e=sp.symbols('e')                                   # order counter
u,v=sp.symbols('u v')                               # the two tables' fields (first order)
c11,c12,c13,c22,c23=sp.symbols('c11 c12 c13 c22 c23')
c33=u*v-c11-c22                                     # trace of the tensor count is u v
chi=sp.Matrix([[c11,c12,c13],[c12,c22,c23],[c13,c23,c33]])
U,V=e*u,e*v
L=(1+U)*(1+V); N=(1-U*V)/L
h=sp.Matrix(3,3,lambda i,j:(2*u*v if i==j else 0)-8*chi[i,j])          # the repair's part, second order
g=sp.zeros(4,4); g[0,0]=-N**2
for i in range(3):
    for j in range(3): g[i+1,j+1]=(L**2 if i==j else 0)+e**2*h[i,j]
ser=lambda x: sp.expand(sp.series(sp.simplify(x),e,0,3).removeO())
det=sp.simplify(g.det()); root=sp.sqrt(-det); gi=g.inv()
print("exact, no repair: root(-det) g^11 =", sp.simplify((N*L**3)*(1/L**2)), " ; -root(-det) g^00 times that =", sp.simplify((L**3/N)*(N*L)))
G=sp.zeros(4,4)
for a in range(4):
    for b in range(4): G[a,b]=ser(root*gi[a,b])
psi=sp.Matrix(3,3,lambda i,j:(u*v if i==j else 0)-2*chi[i,j])          # this afternoon's potential
print("space part minus (delta - 4 e^2 Psi):", sp.simplify(G[1:,1:]-(sp.eye(3)-4*e**2*psi)))
print("time part:", sp.factor(G[0,0]), " ; for no charge (u = v = W/2):", sp.expand(G[0,0].subs({u:sp.Symbol('W')/2,v:sp.Symbol('W')/2})))
print("time-space part:", [G[0,k] for k in range(1,4)])
