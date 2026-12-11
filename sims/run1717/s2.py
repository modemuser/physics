exec(open('s1.py').read().split("lam=sp.symbols")[0])
lam=sp.symbols('lam')
ts=[sp.Rational(1,3),sp.Rational(1,2),sp.Rational(1,5)]
T=build(ts,'IIb1'); fl=sp.factor_list(T.charpoly(lam).as_expr())
cs=[sp.cos(sp.Symbol('a'))]
C=1;S=1
for a in range(3):
    c=(1-ts[a]**2)/(1+ts[a]**2); s=2*ts[a]/(1+ts[a]**2); C*=c; S*=s
cc=[(1-t**2)/(1+t**2) for t in ts]; ss=[2*t/(1+t**2) for t in ts]
print('C',C,'S',S,'C+S',C+S,'C-S',C-S)
for f,m in fl[1]:
    p=sp.Poly(f,lam)
    if p.degree()==2:
        co=p.all_coeffs(); print('quadratic',co,'=> cos w =',-co[1]/2/co[0])
    else:
        print('sextic coeffs',p.all_coeffs())
# candidates for cos w:  C, C+-S, cos k_a, products
print('cos k',[ (c**2-s**2) for c,s in zip(cc,ss)],'prod',sp.prod([c**2-s**2 for c,s in zip(cc,ss)]))
print('c_a c_b etc', cc[0]*cc[1],cc[1]*cc[2],cc[0]*cc[2])
