import sympy as sp, mpmath as mp
Za,k,nr=sp.symbols('Za kappa n_r',positive=True)
psi=sp.asin(Za/k)
# vector sum n_r + kappa e^{i psi}
x=nr+k*sp.cos(psi); y=k*sp.sin(psi)
E_geo=x/sp.sqrt(x**2+y**2)                      # cos theta
n=nr+k; delta=k-sp.sqrt(k**2-Za**2)
E_dirac=1/sp.sqrt(1+(Za/(n-delta))**2)
print("P1 symbolic difference:", sp.simplify(E_geo-E_dirac))
print("P2 ground state (n_r=0):", sp.simplify(E_geo.subs(nr,0)))
mp.mp.dps=40
a=mp.mpf(1)/mp.mpf('137.035999'); me=mp.mpf('510998.95')  # eV, from memory
def geo(n,j,Z=1):
    kk=j+mp.mpf(1)/2; ps=mp.asin(Z*a/kk); r=n-kk
    return me*mp.cos(mp.atan2(kk*mp.sin(ps), r+kk*mp.cos(ps)))
def dirac(n,j,Z=1):
    kk=j+mp.mpf(1)/2; d=kk-mp.sqrt(kk**2-(Z*a)**2)
    return me/mp.sqrt(1+(Z*a/(n-d))**2)
lv={(n,j):geo(n,mp.mpf(j)) for n,js in ((1,[.5]),(2,[.5,1.5]),(3,[.5,1.5,2.5])) for j in js}
for key,v in lv.items(): print("level",key,"E-m [eV] =",mp.nstr(v-me,15)," |geo-dirac| =",mp.nstr(abs(v-dirac(*key)),3))
s=lv[(2,1.5)]-lv[(2,.5)]
print("P3 2p3/2-2p1/2:",mp.nstr(s,6),"eV =",mp.nstr(s/mp.mpf('4.135667696e-15')/1e9,6),"GHz")
h=mp.mpf('1239.841984')  # eV nm
for (u,d) in [((3,.5),(2,.5)),((3,1.5),(2,.5)),((3,.5),(2,1.5)),((3,1.5),(2,1.5)),((3,2.5),(2,1.5))]:
    print("P4 H-alpha",u,"->",d,"vacuum nm:",mp.nstr(h/(lv[u]-lv[d]),12))
