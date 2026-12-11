import sympy as sp, json, numpy as np
res={}
G=sp.eye(4)-sp.ones(4,4)    # n_i.n_j, diag 0, off -1
sq=lambda v:(v.T*G*v)[0]
e=lambda i: sp.Matrix([1 if j==i else 0 for j in range(4)])
res['n_i^2']=[sq(e(i)) for i in range(4)]
res['(ni-nj)^2']=sq(e(0)-e(1)); res['(ni+nj)^2']=sq(e(0)+e(1)); res['(ni-nj).(ni+nj)']=((e(0)-e(1)).T*G*(e(0)+e(1)))[0]
res['sum=2ni null']=sq((e(0)-e(1))+(e(0)+e(1)))
# unit normalised triangle: c = (ni-nj) + (ni+nj)/sqrt2
c=(e(0)-e(1))+(e(0)+e(1))/sp.sqrt(2); res['c^2 (hypotenuse^2)']=sp.simplify(sq(c))
b=(e(0)+e(1))/sp.sqrt(2); res['time leg b^2']=sp.simplify(sq(b)); a=(e(0)-e(1)); res['space leg a^2']=sq(a); res['a.b']=sp.simplify((a.T*G*b)[0])
# forms on coefficient vector a_i
a_=sp.Matrix(sp.symbols('a0:4')); T=sum(a_)
s=[sp.Matrix([sp.Rational(1,2)*x for x in v]) for v in [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]]
x=sum((a_[i]*s[i] for i in range(4)),sp.zeros(3,1)); xx=(x.T*x)[0]
S2=sum(t**2 for t in a_)
QE=sp.expand((a_.T*G*a_)[0])
res['S2-(xx+T^2/4)']=sp.simplify(S2-xx-T**2/4)
res['QE-(xx-3/4T^2)']=sp.simplify(QE-(xx-sp.Rational(3,4)*T**2))
res['QE - (S2-T^2)']=sp.simplify(QE-(S2-T**2))
QW=xx-T**2/4
res['S2 with T->iT == QW']=sp.simplify(sp.expand((xx+(sp.I*T)**2/4)-QW))==0
res['S2 with T->iT vs QE: difference']=sp.simplify(sp.expand(xx+(sp.I*T)**2/4)-QE)
res['S2 with T->i sqrt3 T == QE']=sp.simplify(sp.expand(xx+(sp.I*sp.sqrt(3)*T)**2/4)-QE)==0
# dual forms on covector p_i = k.s_i + nu
k=sp.Matrix(sp.symbols('kx ky kz')); nu=sp.symbols('nu')
p=sp.Matrix([ (k.T*s[i])[0]+nu for i in range(4)])
GE=G; GW=sp.eye(4)-sp.ones(4,4)/2
for name,Gm in [('S2*',sp.eye(4)),('QE*',GE),('QW*',GW)]:
    res[name+'(p)']=sp.simplify(sp.expand((p.T*Gm.inv()*p)[0]))
json.dump({k_:str(v) for k_,v in res.items()},open('tB1_results.json','w'),indent=1)
for k_,v in res.items(): print(k_,v)
