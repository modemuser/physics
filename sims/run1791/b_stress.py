"""B3. Stress between two static sources: Maxwell's for turns, the weighted Einstein stress J for counts, and J split.
Flat space.  Flux through planes z = z0 between bodies at z = -A, +A (A = 1, d = 2)."""
import sympy as sp, mpmath as mp, json
x,y,z = sp.symbols('x y z', real=True)
A = 1
a1,a2 = sp.symbols('a1 a2', real=True)  # source strengths
r1 = sp.sqrt(x**2+y**2+(z+A)**2); r2 = sp.sqrt(x**2+y**2+(z-A)**2)
mp.mp.dps = 25
def flux(expr, vals, z0):
    e = expr.subs(vals).subs({y:0, z:z0})
    f = sp.lambdify(x, e, 'mpmath')
    return mp.quad(lambda s: 2*mp.pi*s*f(s), [0,0.5,1,2,5,20,mp.inf])/(8*mp.pi)
out = {}
# Maxwell: phi = Q1/r1 + Q2/r2, E = -grad phi; momentum flux 8 pi T_zz = 2 (|E|^2/2 - E_z^2)
phi = a1/r1 + a2/r2
E = [-sp.diff(phi,v) for v in (x,y,z)]
E2 = sum(e**2 for e in E)
TzzEM8pi = 2*(E2/2 - E[2]**2)
# gravity: u = M1/(2 r1) + M2/(2 r2), J_zz = 2[u u_zz - 3 u_z^2 + |grad u|^2] (harmonic u: Lap u = 0)
u = a1/(2*r1) + a2/(2*r2)
g = [sp.diff(u,v) for v in (x,y,z)]; g2 = sum(e**2 for e in g)
Jzz = 2*(u*sp.diff(u,z,2) - 3*g[2]**2 + g2)
S_part = -4*(g[2]**2 - g2/2)            # -4 S_zz(u), the Maxwell-shaped piece
R_part = 2*(u*sp.diff(u,z,2) - g[2]**2)  # the rest
assert sp.simplify(Jzz - S_part - R_part) == 0
vals = {a1: sp.Rational(3,10), a2: sp.Rational(7,10)}
for z0 in (0, sp.Rational(-1,2), sp.Rational(2,5)):
    fe = flux(TzzEM8pi, vals, z0); fj = flux(Jzz, vals, z0); fs = flux(S_part, vals, z0); fr = flux(R_part, vals, z0)
    print(f'z0={z0}: Maxwell flux {mp.nstr(fe,18)}  J flux {mp.nstr(fj,18)}  split S {mp.nstr(fs,18)}  rest {mp.nstr(fr,18)}   a1 a2/d^2 = {0.3*0.7/4}')
    out[str(z0)] = dict(maxwell=mp.nstr(fe,20), J=mp.nstr(fj,20), S=mp.nstr(fs,20), rest=mp.nstr(fr,20), a1a2_over_d2=0.3*0.7/4)
# symbolic: the 'rest' piece  u u_ij - u_i u_j  is divergence free for harmonic u (check)
u_ = sp.Function('u')(x,y,z)
rest = lambda i,j: u_*sp.diff(u_,[x,y,z][i],[x,y,z][j]) - sp.diff(u_,[x,y,z][i])*sp.diff(u_,[x,y,z][j])
div = [sp.expand(sum(sp.diff(rest(i,j),[x,y,z][i]) for i in range(3))) for j in range(3)]
lap = sum(sp.diff(u_,v,2) for v in (x,y,z))
print('div of (u u_ij - u_i u_j), j=z:', sp.simplify(div[2] - (u_*sp.diff(lap,z) - sp.diff(u_,z)*lap)))
json.dump(out, open('<local-path>','w'), indent=1)
