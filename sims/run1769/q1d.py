from pairlib import *
import pickle
raw=pickle.load(open('comm_cos0.pkl','rb'))
B=[sp.Matrix([[sp.Rational(x) for x in r] for r in b]) for b in raw]
ide=[sp.Matrix([[sp.Rational(x) for x in r] for r in e]) for e in pickle.load(open('idems.pkl','rb'))]
a=sp.symbols('a0:8'); X=sum((a[i]*B[i] for i in range(8)),sp.zeros(16,16))
sol=sp.linsolve(list(X+X.T),*a); print("skew elements param:",sol)
(t,)=sol; free=sorted(set().union(*[sp.sympify(v).free_symbols for v in t]),key=str); print(free)
basis=[]
for f in free:
    sub={g:(1 if g==f else 0) for g in free}
    basis.append(X.subs(dict(zip(a,[sp.sympify(v).subs(sub) for v in t]))))
print("skew dim",len(basis))
# split by idempotents
for k,e in enumerate(ide):
    sk=[e*b for b in basis]
    r=sp.Matrix([list(m) for m in sk]).rank(); print("idempotent",k,"skew part dim",r)
    # pick basis of 3, print squares
    S=[]; 
    M=sp.Matrix([list(m) for m in sk]).T
    cols=M.columnspace()
    for cvec in cols: S.append(sp.Matrix(cvec).reshape(16,16))
    Gm=[[ -(p*q).trace()/8 for q in S] for p in S]; print("Gram (-tr/8):",sp.Matrix(Gm))
    pickle.dump(S,open(f'skew{k}.pkl','wb'))
