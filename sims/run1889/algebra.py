# exact algebra (sympy) for the fall law of the walk's shell; part of run 1889
import sympy as sp
m,r,q,w,eps=sp.symbols('m r q w epsilon',positive=True)
# conservation: N*w_e(q)=N0*m  ->  w_e = m*r, r=N0/N ; shell cos w = cos m cos q
# v_g = dw/dq = cos m sin q / sin w
cosq=sp.cos(m*r)/sp.cos(m)
v2=sp.simplify((sp.cos(m)**2*(1-cosq**2))/sp.sin(m*r)**2)
print("v^2 =",v2)
claim=1-sp.sin(m)**2/sp.sin(m*r)**2
print("difference to claim (numeric spot):",[sp.N((v2-claim).subs({m:0.3,r:rr})) for rr in (1.2,2,5)])
# acceleration from rest: r=1+eps
ser=sp.series(claim.subs(r,1+eps),eps,0,2).removeO()
print("v^2 at r=1+eps:",sp.simplify(ser), " ratio to Einstein 2 eps:",sp.simplify(ser/(2*eps)))
print("m cot m series:",sp.series(m*sp.cot(m),m,0,6))
# small-m expansion of v^2 at fixed r
print(sp.series(claim,m,0,6))
# reading B (old map walk_fall: theta=m N, N0 : mass angle scaled by clock): v^2 = 1 - sin^2(m/r)/sin^2(m)
B=1-sp.sin(m/r)**2/sp.sin(m)**2
print(sp.series(B,m,0,4))
