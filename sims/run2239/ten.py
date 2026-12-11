"""run2239 ten.py (sympy, exact): A1 the static operators; A4 the shares about the carrier; B the ten.
B1 spans: E12's four links, 4 + 6 symmetric products; the eight corner dyads; five points (E12's four links with
minus their sum; E13's five link directions in four space dimensions).
B2 a body's four-velocity on the four links, u = sum w_i n_i, and its source m u u = m sum w_i w_j n_i n_j.
B3 the ten fields H_ij, each by the wave rule with source m w_i w_j: h_bar = sum H_ij n_i n_j = 4 m u u / R';
the metric to 1PN in the form of CRY-2066: k, lambda, mu.
B4 D^4: u u = (3/4) <D^4 k k> - eta/4 on the sphere (all orders), and on the eight corner directions (order by order)."""
import sympy as sp
out=[]
def P(*a):
    s=' '.join(str(x) for x in a); print(s); out.append(s)
# ---------- A1
k1,k2,k3,lam=sp.symbols('k1 k2 k3 lambda')
m8=sp.cos(k1/2)*sp.cos(k2/2)*sp.cos(k3/2)
P('A1 heat law (counts as walkers, CRY-567 B): 2 n(t+1) = m n(t) + n(t-1) + 2 s  -> static: (1 - m) n = s')
P('A1 wave rule (place total / running sum):   u(t+1) + u(t-1) = 2 m u(t) + s -> static: 2 (1 - m) u = s')
P('   one operator 1 - m(k), m =',m8,'; static fields differ only by the factor 2 in the source: n = s G, u = (s/2) G')
# ---------- A4
a0,w0=sp.symbols('alpha0 omega0',positive=True); x,y,eps=sp.symbols('x y epsilon',real=True)
amp=sp.sqrt(a0)+sp.I*sp.sqrt(w0)+eps*(x+sp.I*y)
al=sp.re(amp)**2; om=sp.im(amp)**2
du=sp.series(sp.expand(om-al),eps,0,3).removeO()
P('A4 shares about the carrier amp = sqrt(alpha0) + i sqrt(omega0) + eps phi, phi = x + i y:')
P('   delta u = omega - alpha =',sp.simplify(du.coeff(eps,1)),'* eps  +',sp.simplify(du.coeff(eps,2)),'* eps^2')
chi=sp.symbols('chi',real=True); R_=sp.symbols('R',positive=True)
avg1=sp.integrate(du.coeff(eps,1).subs({x:R_*sp.cos(chi),y:R_*sp.sin(chi)}),(chi,0,2*sp.pi))/(2*sp.pi)
avg2=sp.integrate(du.coeff(eps,2).subs({x:R_*sp.cos(chi),y:R_*sp.sin(chi)}),(chi,0,2*sp.pi))/(2*sp.pi)
P('   averaged over the phase chi of phi = R e^{i chi}: first order',sp.simplify(avg1),', second order',sp.simplify(avg2),
  '; the total count |amp|^2 - 1 averages to eps^2 R^2 (a 1/r field gives 1/r^2)')
# ---------- B1
eps4=[sp.Matrix([1,1,1]),sp.Matrix([1,-1,-1]),sp.Matrix([-1,1,-1]),sp.Matrix([-1,-1,1])]
s=[e/2 for e in eps4]
def n(i,kap=1): return sp.Matrix([1]+list(s[i]))
def symvec(M):  # 10 components of a symmetric 4x4
    return [M[a,b] for a in range(4) for b in range(a,4)]
prods=[]
for i in range(4):
    for j in range(i,4):
        M=n(i)*n(j).T; M=(M+M.T)/2; prods.append(symvec(M))
A=sp.Matrix(prods)
P('B1 (a) E12 four links n_i = (1; eps_i/2): rank of the 10 symmetric products n_(i n_j), i <= j:',A.rank(),', det',sp.simplify(A.det()))
Ad=sp.Matrix([symvec(n(i)*n(i).T) for i in range(4)])
P('   the four link dyads n_i n_i alone: rank',Ad.rank(),'; the six cross products complete it to',A.rank())
# E content of the cross products: traceless diagonal strain
for (i,j) in [(0,1),(0,2),(2,3)]:
    M=n(i)*n(j).T; M=(M+M.T)/2; sp_=M[1:,1:]
    P(f'   cross ({i+1},{j+1}) spatial part diag',list(sp_.diagonal()),'-> E part (h_xx - h_yy, h_yy - h_zz) =',(sp_[0,0]-sp_[1,1],sp_[1,1]-sp_[2,2]))
corners=[sp.Matrix([a,b,c]) for a in (1,-1) for b in (1,-1) for c in (1,-1)]
D8=sp.Matrix([symvec((sp.Matrix([1]+list(c/sp.sqrt(3))))*(sp.Matrix([1]+list(c/sp.sqrt(3)))).T) for c in corners])
P('   the eight corner dyads k_a k_a (k = (1, corner/sqrt3)): rank',D8.rank(),'(E missing: the spatial diagonal of every corner dyad is (1/3, 1/3, 1/3))')
nn=[n(i) for i in range(4)]; n5=-(nn[0]+nn[1]+nn[2]+nn[3])
five=nn+[n5]
F=sp.Matrix([symvec((five[a]*five[b].T+five[b]*five[a].T)/2) for a in range(5) for b in range(a+1,5)])
P('B1 (b) five points {n_1..n_4, -sum n_i = (-4; 0)} (the four links and the time axis): rank of the 10 pair products',F.rank())
r5=sp.sqrt(5)
s13=[sp.Matrix(list(eps4[i]/2)+[-1/(2*r5)]) for i in range(4)]+[sp.Matrix([0,0,0,2/r5])]
P('   E13 five link directions in four space dimensions (CRY-663): sum =',list(sum(s13,sp.zeros(4,1))),
  '; Gram', [sp.nsimplify(s13[0].dot(s13[j])) for j in range(5)])
F13=sp.Matrix([[ ((s13[a]*s13[b].T+s13[b]*s13[a].T)/2)[p,q] for p in range(4) for q in range(p,4)] for a in range(5) for b in range(a+1,5)])
P('   their ten pair products span Sym^2 of a four-dimensional SPACE: rank',F13.rank(),'(no time component: spatial metric, as CRY-663)')
# ---------- B2
V1,V2,V3=sp.symbols('V1 V2 V3',real=True); V=sp.Matrix([V1,V2,V3]); V2s=V1**2+V2**2+V3**2
g=1/sp.sqrt(1-V2s)
w=[g*(sp.Rational(1,4)+s[i].dot(V)) for i in range(4)]
u=sp.Matrix([g]+list(g*V))
res=sp.simplify(sum((w[i]*nn[i] for i in range(4)),sp.zeros(4,1))-u)
P('B2 link weights w_i = gamma (1/4 + s_i.V): sum w_i n_i - u =',list(res))
uu=u*u.T; src=sum((w[i]*w[j]*nn[i]*nn[j].T for i in range(4) for j in range(4)),sp.zeros(4,4))
P('   m u u = m sum_ij w_i w_j n_i n_j: residual',sp.simplify(src-uu)==sp.zeros(4,4),'; ten coefficients: w_i^2 (4), 2 w_i w_j (6): products of four link weights (rank one)')
# ---------- B3: metric to 1PN from h_bar = 4 m u u / R'
m,r,e=sp.symbols('m r e',positive=True); nx,ny,nz=sp.symbols('n_x n_y n_z',real=True)
nvec=sp.Matrix([nx,ny,nz])
eta=sp.diag(-1,1,1,1)
# comoving distance: R'^2 = r^2 + gamma^2 (n.V)^2 r^2 ... with x = r n relative to the source now: R'^2 = r^2 + (gamma^2 - 1)(n.V)^2 r^2 / V^2 * V^2
nV=nvec.dot(V)
Rp=r*sp.sqrt(1+g**2*nV**2)  # |x_perp|^2 + gamma^2 x_par^2 with x_par = r n.V/|V|: = r^2 (1 + (gamma^2-1)(n.V)^2/V^2); use exact form below
Rp=r*sp.sqrt(1+(g**2-1)*nV**2/V2s)
hbar_up=4*m*uu/Rp
hbar_dn=eta*hbar_up*eta
tr=sum(eta[a,a]*hbar_dn[a,a] for a in range(4))
h=hbar_dn-sp.Rational(1,2)*eta*tr
def ser(expr,order):
    return sp.series(expr.subs({V1:e*V1,V2:e*V2,V3:e*V3}),e,0,order).removeO().subs(e,1)
h00=sp.simplify(ser(h[0,0],3).subs(nx**2+ny**2+nz**2,1))
U=m/r*(1-nV**2/2)
P('B3 h_bar^{mu nu} = 4 m u^mu u^nu / R\' (each H_ij by the wave rule with source m w_i w_j; comoving solution, 2237):')
P('   h_00 to O(V^2) =',sp.factor(sp.expand(h00)))
lamfit=sp.simplify(sp.expand(h00-2*U)/(m/r*V2s))
P('   h_00 - 2U with U = (m/r)(1 - (n.V)^2/2) [mu = 1]: (h_00 - 2U)/(U V^2) at leading order =',lamfit,' -> lambda =',lamfit)
h0=[sp.simplify(ser(h[0,i+1],2)) for i in range(3)]
P('   h_0i to O(V) =',h0,' -> k =',sp.simplify(-h0[0]/(m/r*V1)))
hij=sp.simplify(ser(h[1,1],1)); hxy=sp.simplify(ser(h[1,2],1))
P('   h_ij at O(V^0): h_xx =',hij,', h_xy =',hxy,' -> (1 + 2U) delta_ij')
# check of mu: 1/R' expansion
P('   1/R\' to O(V^2) =',sp.simplify(ser(1/Rp,3)),' = (1/r)(1 - (n.V)^2/2): mu = 1')
# harmonic gauge for the comoving solution: u^mu d_mu f(x - V t) = gamma (d_t + V.grad) f = 0
P('   gauge: d_mu h_bar^{mu nu} = 4 m u^nu (u^mu d_mu)(1/R\') = 0 for x - V t dependence (identically)')
# ---------- B4 D^4
th,ph,Vz=sp.symbols('theta phi V_z',real=True)
gz=1/sp.sqrt(1-Vz**2)
D=1/(gz*(1-Vz*sp.cos(th)))
kk=sp.Matrix([1,sp.sin(th)*sp.cos(ph),sp.sin(th)*sp.sin(ph),sp.cos(th)])
def sph(f): return sp.simplify(sp.integrate(sp.integrate(f*sp.sin(th),(ph,0,2*sp.pi)),(th,0,sp.pi))/(4*sp.pi))
etaup=sp.diag(-1,1,1,1)
uz=sp.Matrix([gz,0,0,gz*Vz])
comp={}
for (a,b) in [(0,0),(0,3),(3,3),(1,1)]:
    val=sph(D**4*kk[a]*kk[b])
    comp[(a,b)]=sp.simplify(sp.Rational(3,4)*val-etaup[a,b]/4-uz[a]*uz[b])
P('B4 sphere, V along z, exact in V: (3/4)<D^4 k k> - eta/4 - u u, components 00, 03, 33, 11 =',[comp[k] for k in comp])
for pw in (2,3,5,6):
    val=sp.simplify(sp.Rational(3,4)*sph(D**pw*kk[0]*kk[3])-uz[0]*uz[3])
    P(f'   with D^{pw} instead: 03 residual =',sp.simplify(sp.series(val,Vz,0,2).removeO()))
# eight corners, generic V, order by order
khat=[c/sp.sqrt(3) for c in corners]
def corner_sum(pw,order):
    tot=sp.zeros(4,4)
    for c in khat:
        k=sp.Matrix([1]+list(c)); Dc=1/(g*(1-V.dot(c)))
        tot+=Dc**pw*k*k.T
    M=sp.Rational(3,4)*tot/8-etaup/4-uu
    return M.applyfunc(lambda z: sp.simplify(ser(z,order)))
M8=corner_sum(4,4)
P('B4 eight corners, D^4, generic V, residual (3/4)(1/8) sum D_a^4 k_a k_a - eta/4 - u u through O(V^3):')
P('   00:',sp.factor(M8[0,0]),' | 0x:',sp.factor(M8[0,1]),' | xx:',sp.factor(M8[1,1]),' | xy:',sp.factor(M8[1,2]))
M8b=corner_sum(4,3)
P('   through O(V^2): 00',sp.factor(M8b[0,0]),', 0x',sp.factor(M8b[0,1]),', xx',sp.factor(M8b[1,1]),', xy',sp.factor(M8b[1,2]))
open('<local-path>','w').write('\n'.join(out)+'\n')
