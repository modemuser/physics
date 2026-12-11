# Run 1724 part A-D: exact geometry of the family step, candidate phases. sympy exact.
import sympy as sp, numpy as np, json, itertools, math
from sympy import Rational as R, sqrt, pi, acos, Matrix
C=Matrix([[2,0,-1,0,0,0,0,0],[0,2,0,-1,0,0,0,0],[-1,0,2,-1,0,0,0,0],[0,-1,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,-1],[0,0,0,0,0,0,-1,2]])
def mirror(i):
    M=sp.eye(8)
    for b in range(8): M[i,b]-=C[i,b]
    return M
A78=mirror(7)*mirror(6); P=A78*A78
th=Matrix([2,3,4,6,5,4,3,2])
ip=lambda x,y:(x.T*C*y)[0]
assert P**3==sp.eye(8)
Nth=th+P*th+P*P*th
a=Nth/3; c=th-a
om6=Nth
print('<th,th>',ip(th,th),'<a,a>',ip(a,a),'<c,c>',ip(c,c),'<a,c>',ip(a,c),'<th,Pth>',ip(th,P*th))
# is c in span(alpha7,alpha8)?
M=Matrix.hstack(Matrix([0,0,0,0,0,0,1,0]),Matrix([0,0,0,0,0,0,0,1]))
print('c=',c.T,' P-fixed:',(P*a-a).T)
# P-moving part: c in A2 plane (orthogonal to the fixed space) check <c, x> = 0 for fixed x
print('<c,om6>',ip(c,om6),' <c,P c>',ip(c,P*c),' (=-1/3 means 120deg)')
cands=[]  # (group, name, exact expr)
def add(g,n,e): cands.append((g,n,sp.nsimplify(e) if not isinstance(e,sp.Basic) else e))
tt=ip(th,th); aa=ip(a,a); cc=ip(c,c)
Apar=sqrt(aa*cc)          # parallelogram a,c (orthogonal)
Atri=Apar/2
a2cell=sqrt(3); a2cell_h=sqrt(3)/2
# lattice cell of (omega6, alpha7): omega6 perp alpha7
w6=ip(om6,om6); a7=Matrix([0,0,0,0,0,0,1,0]); cellw=sqrt(w6*ip(a7,a7))
print('<om6,om6>',w6,'cell(om6,a7)',cellw, 'vol(om6,a7,a8)',sqrt(sp.Matrix([[w6,0,0],[0,2,-1],[0,-1,2]]).det()))
units={'abs':1,'/<th,th>':tt,'/A2cell':a2cell,'/(sqrt3/2)':a2cell_h,'/<a,a>':aa,'/<c,c>':cc,'/cell(om6,a7)':cellw}
for un,u in units.items():
    add('A1','parallelogram(a,c) '+un,Apar/u); add('A1','triangle(a,c) '+un,Atri/u)
# A1b unit vectors: sin phi cos phi
add('A1','sin(phi)cos(phi) = parallelogram of unit-normalised theta parts',sqrt(R(1,3)*R(2,3)))
add('A1','half of it',sqrt(R(1,3)*R(2,3))/2)
# A2 swept on helix projected on A2 plane: across points 0,c,c+Pc: equilateral side^2 = cc, r^2 = cc/3
r2=cc/3; r=sqrt(r2)
tri_pts=R(3,4)*sqrt(3)*r2          # triangle of three points
sector=r2*(2*pi/3)/2               # disc sector per step, centred on helix axis
tri_step=R(1,2)*r2*sqrt(3)/2       # triangle axis,x_n,x_n+1 per step
add('A2','triangle of the 3 across points (per cycle)',tri_pts); add('A2','  per step',tri_pts/3)
add('A2','triangle axis,x_n,x_n+1 per step',tri_step); add('A2','disc sector per step r^2 pi/3',sector)
add('A2','disc sector per step / pi',sector/pi); add('A2','disc area r^2 pi',pi*r2)
add('A2','across triangle (O,c,Pc) per step from the origin',R(1,2)*cc*sqrt(3)/2)
# A3 plane with arrow: polygon area under sinusoid with u=c/|c|; per step
add('A3','plane(arrow,c) polygon per step',R(1,2)*sqrt(aa)*sqrt(cc))
# A4 spherical
Om=3*acos(R(1,3))-pi
add('A4','spherical triangle theta,P theta,P^2 theta',Om); add('A4','  a third (holonomy per step)',Om/3)
add('A4','  fraction of sphere Om/4pi',Om/(4*pi))
add('A4','hemisphere/3 (across images on a great circle)',2*pi/3)
phi=sp.atan(sqrt(R(1,2)))
add('C','angle phi(theta,arrow)',phi); add('C','2 phi = arccos(1/3)',2*phi); add('C','pi/2-phi',pi/2-phi); add('C','phi/3',phi/3);add('C','phi^2',phi**2)
add('C','sin^2(phi) cos^2(phi) * ... product of shares',R(2,9))
# B flux
for nm,p in [('om6',om6),('theta',th),('a',a),('c',c)]:
    for nm2,x in [('om6',om6),('a',a),('theta',th)]:
        v=ip(p,x); add('B','<%s,%s>'%(nm,nm2),v)
for nu in [R(1),R(2,3),R(1,3)]:
    add('B','nu=%s per translation, 1/3 translation per step'%nu,nu/3)
add('B','nu_len x |a| with nu_len=1',sqrt(aa)); add('B','|a|*|theta|... <a,theta>*|c|',ip(a,th)*sqrt(cc))
# C helix
b=2*sqrt(3)/(2*pi)  # pitch per turn = 3|a| = 3*2/sqrt3
pitch=3*sqrt(aa); b=pitch/(2*pi)
step_arc=(2*pi/3)*sqrt(r2+b**2)
kap=r/(r2+b**2); tau=b/(r2+b**2)
add('C','helix radius r',r); add('C','helix radius^2',r2); add('C','pitch per turn',pitch); add('C','b = pitch/2pi',b)
add('C','helix angle atan(pitch/(2 pi r))',sp.atan(pitch/(2*pi*r))); add('C','arc per step',step_arc)
add('C','curvature',kap); add('C','torsion',tau); add('C','curvature x arc',kap*step_arc); add('C','torsion x arc',tau*step_arc)
add('C','turn per step 2pi/3',2*pi/3)
add('C','advance per step in units of radius |a|/r',sqrt(aa)/r); add('C','|c|/r (chord, unit circle)',sqrt(cc)/r)
add('C','r/|a|',r/sqrt(aa)); add('C','2pi/3 * r/|a|',2*pi/3*r/sqrt(aa))
add('C','arc across per step on unit cylinder 2pi/3 * (r/|theta|)',2*pi/3*r/sqrt(tt))
add('C','chord polygon step |theta|',sqrt(tt))
base=[(g,n,e) for g,n,e in cands]
fl=[(g,n,e,float(e.evalf(30))) for g,n,e in base]
var={'x1':lambda v:v,'/2':lambda v:v/2,'/3':lambda v:v/3,'/6':lambda v:v/6,'x2':lambda v:v*2,'x3':lambda v:v*3,'mod 2pi':lambda v:v%(2*math.pi)}
target=2/9; rows=[]; allv=[]
for g,n,e,v in fl:
    ex_hit=[]
    for vn,f in var.items():
        w=f(v); allv.append(w)
        if abs(w-target)<1e-3 or (vn=='x1' and abs(v-target)<1e-3): ex_hit.append((vn,w))
    rows.append((g,n,str(e),v,ex_hit))
for g,n,e,v,h in rows: print('%-3s %-62s %-34s %12.6f %s'%(g,n,e,v,h if h else ''))
N=len(allv); print('base',len(fl),'variants',len(var),'N values',N)
hits=[(g,n,vn,w) for (g,n,e,v,h) in rows for vn,w in h]
print('hits within 1e-3 of 2/9 (any variant):',len(hits))
for h in hits: print('   ',h)
# chance: values positive in [0.05, 20] log-uniform approx; P(hit)= 2e-3/(target*ln(400))
pr=2e-3/(target*math.log(400)); print('per-value chance %.4f; expected hits in N: %.2f; P(at least one) %.3f'%(pr,N*pr,1-(1-pr)**N))
# Monte Carlo: random log-uniform values, same N, within 1e-3 of 2/9
rng=np.random.default_rng(1); T=200000; x=np.exp(rng.uniform(math.log(0.05),math.log(20),(T,N)))
print('MC P(>=1 hit in N):',np.mean((abs(x-target)<1e-3).any(axis=1)))
# empirical: distinct base values only (variants of the same base are not independent)
json.dump([(g,n,e,v) for g,n,e,v,h in rows],open('t1_results.json','w'),indent=1)
