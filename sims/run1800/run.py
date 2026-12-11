import sympy as sp, json
r,k,L,n,m,rho,u=sp.symbols('r k L n m rho u',positive=True)
res={}
# Newtonian: V=L^2/(2r^2)-k/r^n ; circular: V'=0 -> L^2 = n k r^(2-n); V''>0 iff (2-n)>0
V=L**2/(2*r**2)-k/r**n
L2=sp.solve(sp.diff(V,r),L**2)[0]
V2=sp.simplify(sp.diff(V,r,2).subs(L**2,L2)*r**(n+2)/k)
res['newton_V2_factor']=str(V2)   # expect n*(2-n)?? checked below
res['newton_stable_iff']='n<2' if sp.simplify(V2-(2-n)*n)==0 or sp.simplify(V2/(2-n)).is_positive else str(V2)
# relativistic isotropic: E^2 = N^2 (1+L^2/(psi^4 rho^2)) for circular; stability: V''>0
def analyse(d,mm=1):
    uu=m/rho**(d-2); psi=1+uu; N=(1-uu)/(1+uu)
    Vv=N**2*(1+L**2/(psi**4*rho**2))
    L2=sp.solve(sp.diff(Vv,rho),L**2)[0]
    V2=sp.diff(Vv,rho,2).subs(L**2,L2)
    return sp.simplify(L2),sp.simplify(V2)
for d in (3,7):
    L2,V2=analyse(d)
    sub=sp.simplify(V2.subs(m,1))
    # sample sign for rho beyond horizon (u<1 -> rho>1) and L2>0
    import numpy as np
    f=sp.lambdify(rho,sub,'numpy'); g=sp.lambdify(rho,L2.subs(m,1),'numpy')
    xs=np.concatenate([np.linspace(1.0001,3,60000),np.linspace(3,1e3,60000)])
    good=[(x) for x in xs if g(x)>0]
    stable=[x for x in good if f(x)>0]
    res[f'd{d}']={'L2_positive_range':[min(good),max(good)] if good else None,
        'stable_orbit_rho_range':[min(stable),max(stable)] if stable else None,'L2':str(L2)}
    if d==3:
        # ISCO: V2=0 solve exactly in u ; areal R=psi^2 rho
        sol=sp.solve(sp.numer(sp.together(sub)),rho)
        res['d3_roots']=[str(s) for s in sol]
        iscos=[]
        for s in sol:
            sv=complex(sp.N(s))
            if abs(sv.imag)<1e-12 and sv.real>1:
                x=sv.real; R=(1+1/x)**2*x; iscos.append((x,R))
        res['d3_isco_rho_R_(m=1,M=2)']=iscos; res['d3_R_over_M']=[R/2 for _,R in iscos]
    if d==7:
        # exact: sign of V2 numerator polynomial in u=m/rho^5, u in (0,1)
        P=sp.Poly(sp.numer(sp.together(sub)),rho)
        res['d7_V2_numerator_poly_in_rho(m=1)']=str(sp.factor(P.as_expr()))
        res['d7_real_roots_rho>1']=[str(sp.N(r_,15)) for r_ in sp.real_roots(P) if r_>1]
        res['d7_denominator_factor']=str(sp.factor(sp.denom(sp.together(sub))))
json.dump(res,open('results.json','w'),indent=1,default=str)
print(json.dumps(res,indent=1,default=str))
