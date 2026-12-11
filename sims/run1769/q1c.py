from pairlib import *
import pickle
raw=pickle.load(open('comm_cos0.pkl','rb'))
B=[sp.Matrix([[sp.Rational(x) for x in r] for r in b]) for b in raw]
n=8
Amat=sp.Matrix([list(b) for b in B]).T
def coords(M): return Amat.gauss_jordan_solve(sp.Matrix(list(M)))[0]
def inA(M):
    try: coords(M); return True
    except Exception: return False
print("closed under transpose:", all(inA(b.T) for b in B))
z=B[4]+B[5]+B[6]; one=B[7]
# idempotents in centre: e = x*1 + y*z, e^2=e
x,y=sp.symbols('x y'); e=x*one+y*z
eq=list((e*e-e).applyfunc(sp.expand)); 
print("z^2 in span{1,z}:",coords(z*z).T)
sol=sp.solve(eq,[x,y],dict=True); print(sol)
idems=[ (s_[x]*one+s_[y]*z) for s_ in sol if s_[x]*one+s_[y]*z not in (sp.zeros(16,16),one)]
for e in idems:
    print("idempotent rank",e.rank(),"trace",e.trace(), "symmetric:", e==e.T)
pickle.dump([ [list(map(str,r)) for r in e.tolist()] for e in idems],open('idems.pkl','wb'))
