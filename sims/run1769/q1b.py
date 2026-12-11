from pairlib import *
import pickle
raw=pickle.load(open('comm_cos0.pkl','rb'))
B=[sp.Matrix([[sp.Rational(x) for x in r] for r in b]) for b in raw]
n=len(B)
def coords(M):
    A=sp.Matrix([list(b) for b in B]).T   # 256 x 8
    sol=A.gauss_jordan_solve(sp.Matrix(list(M)))
    return sol[0]
# closure under product
for i in range(n):
    for j in range(n): coords(B[i]*B[j])
print("closed under product, dim",n)
# identity in algebra
print("identity in span:", coords(sp.eye(16)).T)
# centre: elements z=sum a_i B_i with [z,B_j]=0 all j
a=sp.symbols('a0:8'); Z=sum((a[i]*B[i] for i in range(n)),sp.zeros(16,16))
eqs=[]
for j in range(n): eqs+=list(Z*B[j]-B[j]*Z)
sol=sp.linsolve(eqs,*a); print("centre solution:",sol)
# structure constants
C=[[coords(B[i]*B[j]) for j in range(n)] for i in range(n)]
pickle.dump(C,open('struct.pkl','wb'))
# generic element min poly / eigenvalues of left regular rep
import random
x=sum((random.randint(-3,3)*B[i] for i in range(n)),sp.zeros(16,16))
print("char poly of random element:",sp.factor(x.charpoly().as_expr()))
# which are in the span of the Lean family? the Lean claim: M(Q1,Q2): check dims of ranks
print("ranks of basis:",[b.rank() for b in B])
print("traces:",[b.trace() for b in B])
