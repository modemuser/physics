from pairlib import *
def D2(X,Y): return blk(X,Y)
U08=Rev*S8
def Mcos0(Q1,Q2):
    A=S8*D2(Q1,Q2)*S8
    return sp.Matrix(sp.BlockMatrix([[A,sp.zeros(8,8)],[sp.zeros(8,8),T1*U08*A*U08.T*T1.T]]))
Un=U.subs({c[0]:sp.Rational(3,5),s[0]:sp.Rational(4,5),c[1]:sp.Rational(5,13),s[1]:sp.Rational(12,13),c[2]:sp.Rational(8,17),s[2]:sp.Rational(15,17)})
E=sp.eye(4); X,Y,Zq=Rq
for nm,(a,b) in {"(Rx,Rx)":(X,X),"(Rx,-Rx)":(X,-X),"(Rx,Ry)":(X,Y),"(Rx,Rz)":(X,Zq),"(1,-1)":(E,-E),"(1,1)":(E,E),"(Rx,0)":(X,Z4),"(1,0)":(E,Z4),"(Rx+Ry,Rx+Ry)":(X+Y,X+Y)}.items():
    Q=Mcos0(a,b); C=Q*Un-Un*Q
    print(nm,"||[Q,U]||^2/||Q||^2 =",sp.nsimplify((C.T*C).trace()/(Q.T*Q).trace()))
