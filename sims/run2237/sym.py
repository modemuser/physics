"""run2237 sym.py: long-wavelength limits of the three count laws on the BCC net, and the
comoving field of a moving point source under the wave rule and under the count (diffusive) law.
Units: cube side 1 for k; the mean over the eight neighbours has symbol m(k) = cos(k1/2)cos(k2/2)cos(k3/2)."""
import sympy as sp
k1,k2,k3,eps,lam,w = sp.symbols('k1 k2 k3 epsilon lambda omega', real=True)
m = sp.cos(eps*k1/2)*sp.cos(eps*k2/2)*sp.cos(eps*k3/2)
K2 = k1**2+k2**2+k3**2
out=[]
def P(*a):
    s=' '.join(str(x) for x in a); print(s); out.append(s)

# check the symbol: (1/8) sum over sigma in {+-1}^3 of exp(i k.sigma/2)
sig=[(a,b,c) for a in (1,-1) for b in (1,-1) for c in (1,-1)]
msum=sum(sp.cos(eps*(a*k1+b*k2+c*k3)/2) for a,b,c in sig)/8
P("symbol check (mean_8 = product of cosines):", sp.simplify(sp.expand_trig(msum-m))==0)
ms = sp.series(m,eps,0,7).removeO()

# (iii) wave rule p(t+1)+p(t-1) = 2 mean_8 p : cos(omega) = m
# omega^2 = arccos(m)^2 ; series
x=sp.symbols('x')
acos2 = sp.series(sp.acos(1-x)**2, x, 0, 4).removeO()   # = 2x + x^2/3 + 8x^3/45
om2 = sp.expand(sp.series(acos2.subs(x,1-ms),eps,0,7).removeO())
P("(iii) wave rule: omega^2 =", sp.factor(om2.coeff(eps,2)),"eps^2 +", sp.factor(om2.coeff(eps,4)),"eps^4 + O(eps^6)")
P("     leading: omega^2 = |k|^2/4  -> c = 1/2 cube side per tick:", sp.simplify(om2.coeff(eps,2)-K2/4)==0)
Q4 = sp.expand(om2.coeff(eps,4))
P("     first lattice term Q4 = ", Q4, " ; relative to |k|^4/4^2:")
# on axis and on diagonal
P("     Q4 on axis k=(k,0,0):", sp.simplify(Q4.subs({k2:0,k3:0})), "; on diagonal k=(k,k,k)/sqrt3:", sp.simplify(Q4.subs({k1:k1/sp.sqrt(3),k2:k1/sp.sqrt(3),k3:k1/sp.sqrt(3)})))
# phase speed squared on diagonal  omega^2/k^2 = 1/4 + (Q4/k^2)
# (ii) equal scatter 1/8 to every link (CRY-1278): n(t+1) = mean_8 n(t): lambda = m
lnl = sp.expand(sp.series(sp.log(ms),eps,0,5).removeO())
P("(ii) equal scatter: ln lambda =", sp.factor(lnl.coeff(eps,2)),"eps^2 + ... -> diffusion, D =", sp.Rational(1,8), "cube^2/tick (heat equation, no wave)")
# (i) classical walkers with the squares of S8 (CRY-567 B): 2 lambda^2 - m lambda - 1 = 0
lam_slow = (ms + sp.sqrt(ms**2+8))/4
ll = sp.expand(sp.series(sp.log(lam_slow),eps,0,5).removeO())
P("(i) squares of S8: slow root ln lambda =", sp.factor(ll.coeff(eps,2)),"eps^2 + ... -> diffusion, D = 1/24 cube^2/tick; fast root lambda -> -1/2 (decays)")

# ---- the moving point source -------------------------------------------------
X,Y,Z,b,c,D,V,q = sp.symbols('X Y Z beta c D V q', positive=True)
g = 1/sp.sqrt(1-b**2)
# wave: c^-2 d_t^2 u - Lap u = s/c^2 ; comoving u(x - Vt): (V d_z)^2 u - c^2 Lap u = s
Rp = sp.sqrt(X**2+Y**2+g**2*Z**2)
u = q*g/(4*sp.pi*c**2*Rp)
Vb = b*c
res = sp.simplify(Vb**2*sp.diff(u,Z,2) - c**2*(sp.diff(u,X,2)+sp.diff(u,Y,2)+sp.diff(u,Z,2)))
P("wave rule, comoving u = q gamma/(4 pi c^2 R'), R'^2 = rho^2 + gamma^2 z^2: homogeneous residual away from the source =", res)
# flux normalisation: integrate the source by the divergence form over a small stretched sphere -> check by the stretched-coordinate argument
th=sp.symbols('theta',real=True)
r=sp.symbols('r',positive=True)
ratio = sp.simplify((u/(q/(4*sp.pi*c**2*r))).subs({X:r*sp.sin(th),Y:0,Z:r*sp.cos(th)}))
P("ratio to the rest field at the same place: gamma r/R' =", ratio)
P("   series in beta:", sp.simplify(sp.series(ratio,b,0,5).removeO()))
P("   O(beta) term:", sp.series(ratio,b,0,2).removeO().coeff(b,1), "(none: fore-aft symmetric)")
P("Lienard-Wiechert check: 1/R' = D_ret/r_ret is run 2236 lw.py (exact)")
# diffusion comoving: d_t n = D Lap n + s ; n(x - V t): -V d_z n = D Lap n + q delta
rr = sp.sqrt(X**2+Y**2+Z**2)
nD = q/(4*sp.pi*D*rr)*sp.exp(-(V*rr+V*Z)/(2*D))
resD = sp.simplify(-V*sp.diff(nD,Z) - D*(sp.diff(nD,X,2)+sp.diff(nD,Y,2)+sp.diff(nD,Z,2)))
P("diffusion, comoving n = q/(4 pi D r) exp(-(V r + V.x)/(2D)): residual away from the source =", resD)
ratD = sp.simplify((nD/(q/(4*sp.pi*D*rr))).subs({X:r*sp.sin(th),Y:0,Z:r*sp.cos(th)}))
P("   ratio to rest:", ratD, "; O(V) term:", sp.simplify(sp.series(ratD,V,0,2).removeO().coeff(V,1)))
P("   with D = 1/24 cube^2/tick and V = beta/2: relative O(V) term = -6 beta r (1+cos theta) (r in cubes)")
# the scalar walk's link amounts: a_b(t+1) - a_b(t-1) = (u(x,t) - u(x+b,t-1))/4 at the link level (derived by hand, checked in links.py)
P("link level (by hand, checked numerically in links.py): for S8 = J/4 - 1 on linear amounts,")
P("   u(t+1) + u(t-1) = 2 mean_8 u(t) + mean_8 s(t) - s(t-1)  (injection s emitted 1/8 per link)")
P("   a_b(t+1) - a_b(t-1) = (u(x - b, t) - u(x, t-1))/4  (a_b: arriving at x along b)")
P("   => continuum: d_t a_b = (1/8)(d_t u - b.grad u) = (1/8) k_b^mu d_mu u : one Doppler factor per leg under a boost, not D^4")
open('<local-path>','w').write('\n'.join(out)+'\n')
