import sympy as sp
x,y,z=sp.symbols('x y z',real=True)
M1,M2,d,c,eps=sp.symbols('M1 M2 d c eps',positive=True)
def build(M1,M2,d):
    U=M1/sp.sqrt(x**2+y**2+z**2)+M2/sp.sqrt(x**2+y**2+(z-d)**2)
    X=[x,y,z]
    g=[sp.diff(U,v) for v in X]
    H=[[sp.diff(U,a,b) for b in X] for a in X]
    lap=sum(H[i][i] for i in range(3))
    def G(i,j):
        return 2*(U*(H[i][j]-(1 if i==j else 0)*lap)-3*g[i]*g[j]+(1 if i==j else 0)*sum(q*q for q in g))/(4-U**2)
    return U,G,g
if __name__=="__main__":
    U,G,g=build(M1,M2,d)
    # check midpoint formula equal masses
    Gzz=G(2,2)
    mid=sp.simplify(Gzz.subs({x:0,y:0,z:d/2,M2:M1}).subs(M1,sp.Symbol('M',positive=True)))
    print(mid)
    print(sp.simplify(Gzz.subs({x:0,y:0,z:d/2})) )
