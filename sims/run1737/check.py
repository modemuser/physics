import sympy as sp, numpy as np, random, math
out=[]
def P(*a):
    s=' '.join(str(x) for x in a); print(s); out.append(s)
# ---------- Part 2(i): hand chi identity
P("== (i) hand chi: parametrise by (m, phi), cos w = cos m cos phi")
maxerr=0
for _ in range(2000):
    m=random.uniform(0.01,1.5); ph=random.uniform(0,1.5)
    w=math.acos(math.cos(m)*math.cos(ph))
    s=math.sin(m)/math.sin(w)
    v=math.cos(m)*math.sin(ph)/math.sin(w)       # group speed on a cube axis, k=2phi
    al=(1+v)/2; om=(1-v)/2                       # trace 1, alpha-omega = v
    c=0.5*math.tan(m)/math.tan(w)                # |c|
    e1=abs(4*al*om - s**2); e2=abs(s**2+v**2-1)
    det=al*om-c**2
    e3=abs(4*det-(s*math.sin(ph))**2)            # CRY-676 (iii)
    e4=abs(c/math.sqrt(al*om)-math.cos(ph))      # |c|/sqrt(alpha omega) = cos phi  (new here)
    sm=4*det/(1-4*c**2)
    e5=abs(math.sin(m)**2-sm)                    # sin^2 m = 4 det/(1-4|c|^2) (new here)
    maxerr=max(maxerr,e1,e2,e3,e4,e5)
P("max error over 2000 random (m,phi) of: 4ab=s^2, s^2+v^2=1, 4det=(s sin phi)^2, |c|/sqrt(ab)=cos phi, sin^2 m=4det/(1-4|c|^2):",maxerr)
# alpha=1/3, omega=2/3
al,om=sp.Rational(1,3),sp.Rational(2,3)
s=2*sp.sqrt(al*om); P("alpha=1/3: 2 sqrt(alpha omega) =",s,"=",float(s)," 4 alpha omega =",4*al*om, " u=omega-alpha =",om-al)
psi=sp.acos(sp.sqrt(al)); P("quarter circle: sqrt(alpha)=cos psi: psi =",float(psi),"rad =",float(psi*180/sp.pi),"deg; tan psi =",sp.simplify(sp.tan(psi)),"; theta_B=2psi =",float(2*psi),"; cos theta_B =",sp.simplify(sp.cos(2*psi)), "; sin theta_B =",sp.simplify(sp.sin(2*psi)))
P("family step: cos^2(angle theta,arrow)=2/3 -> psi_f =",float(sp.acos(sp.sqrt(sp.Rational(2,3)))),"deg",float(sp.acos(sp.sqrt(sp.Rational(2,3)))*180/sp.pi),"; 2 psi_f =",float(2*sp.acos(sp.sqrt(sp.Rational(2,3)))),"= arccos(1/3) =",float(sp.acos(sp.Rational(1,3))))
P("sin(2 psi_f) =",sp.simplify(sp.sin(2*sp.acos(sp.sqrt(sp.Rational(2,3))))),"= 2 sqrt2/3; so (cos^2 psi_f)(sin^2 psi_f) = sin^2(2psi_f)/4 =",sp.Rational(8,9)/4)
P("psi(alpha=1/3) + psi_f(along=2/3) =",float(psi+sp.acos(sp.sqrt(sp.Rational(2,3)))),"= pi/2 =",float(sp.pi/2))
# candidates: is any natural angle = 2/9, 2 sqrt(2/9), sqrt(2/9)?
cands={'psi(1/3)':float(psi),'2psi':float(2*psi),'psi_f':float(sp.acos(sp.sqrt(sp.Rational(2,3)))),'arccos(1/3)':float(sp.acos(sp.Rational(1,3))),
 'asin(2sqrt2/3)':float(sp.asin(2*sp.sqrt(2)/3)),'asin(1/3)':math.asin(1/3),'atan(1/3)':math.atan(1/3),'1/3':1/3,'atan(2/9)':math.atan(2/9),'gd(artanh(1/3)) =asin(1/3)':math.asin(1/3),
 'artanh(1/3)':math.atanh(1/3),'ln2/2':math.log(2)/2,'sqrt(2/9)':math.sqrt(2/9),'sqrt(2/9)/2':math.sqrt(2/9)/2,'arcsin(2/9)':math.asin(2/9),'2/9':2/9}
P("angles (rad) vs 2/9 =",2/9)
for k,vv in cands.items(): P("  %-28s %.6f  diff from 2/9: %.2e"%(k,vv,vv-2/9))
P("exact small-angle relation: 4 alpha omega = sin^2 m/sin^2 w; w^2 ~ m^2+phi^2 -> 4 alpha omega ~ m^2/(m^2+phi^2); m = alpha omega needs w = m/s:")
P("  alpha omega=2/9, m=2/9: w ~ m/s =",(2/9)/float(s)," = sqrt2/6 =",math.sqrt(2)/6,"(same number as CRY-706's triangle sqrt2/6: algebra sqrt(alpha omega)/2, not a mechanism)")
# exact m,w for alpha omega = 2/9 at given phi
for ph in [0.05,0.2,0.5,1.0,1.4]:
    s_=2*math.sqrt(2/9); sm=s_**2*math.sin(ph)**2/(1-s_**2*math.cos(ph)**2) if (1-s_**2*math.cos(ph)**2)>0 else float('nan')
    if sm==sm and 0<=sm<=1:
        m=math.asin(math.sqrt(sm)); w=math.asin(math.sin(m)/s_)
        P("  v=1/3: phi=%.2f -> m=%.5f w=%.5f  (4|c|^2=%.4f)"%(ph,m,w,(s_*math.cos(ph))**2))
    else: P("  v=1/3: phi=%.2f -> no real m (1-4|c|^2 <=0 or sin m>1)"%ph)
P("v=1/3 body: m/phi at small angles = ",2*math.sqrt(2),"(phi = m/(2 sqrt2))")
P("limits: rest phi=0: s=1, alpha=omega=1/2, 2|c|=1, det=0 (pure). massless m=0: s=0, c=0, alpha omega=0, det=0. between: det = alpha omega sin^2 phi = (1/4)(sin m/sin w)^2 sin^2 phi >0.")
P("gudermannian: cos theta_B = v = tanh(rapidity), sin theta_B = 2 sqrt(alpha omega) = 1/cosh(rapidity): theta_B = pi/2 + gd(rapidity) (sign by convention)")
# ---------- Part 2(ii): family triangle
P("\n== (ii) family triangle")
d=sp.symbols('delta',real=True); u=sp.exp(sp.I*d)
Pm=sp.Matrix([[0,1,0],[0,0,1],[1,0,0]])
M=sp.eye(3)+(u*Pm+sp.conjugate(u)*Pm.inv())/sp.sqrt(2)
M=sp.simplify(M)
P("M =",M)
P("det M =",sp.simplify(sp.expand(M.det(),complex=True)).rewrite(sp.cos), "  (claimed -1/2 + cos(3 delta)/sqrt2)")
Md=sp.simplify(sp.expand(M.det(),complex=True))
P("  difference from claim:", sp.simplify(Md-(-sp.Rational(1,2)+sp.cos(3*d)/sp.sqrt(2))))
P("det at delta=2/9:", float(Md.subs(d,sp.Rational(2,9))))
P("tr M^2 / (tr M)^2 =",sp.simplify((M*M).trace()/ (M.trace()**2)) , " (Koide Q = 2/3 = purity of M/3)... check sum lam^2/(sum lam)^2 =",sp.simplify(((M*M).trace())/(sum(M[i,i] for i in range(3))**2*0+ (M.dot if False else 9))))
# principal 2x2 blocks
B=M[:2,:2]; P("2x2 block B =",B," det B =",sp.simplify(B.det()))
chi=B/B.trace(); P("block normalised to trace 1 (alpha=omega=1/2): |c|^2 =",sp.simplify(sp.Abs(chi[0,1])**2),"; alpha omega - |c|^2 =",sp.simplify(chi.det()),"; 2sqrt(ab)=1, 2|c| =",sp.simplify(2*sp.Abs(chi[0,1])))
P("  as hand chi: 2|c| = s cos phi with s=1 needs cos phi = 1; here 2|c|=1/sqrt2 so it is NOT a hand chi of identity (d) at rest (there 2|c|=1)")
rho=M/3; P("rho=M/3: diag shares 1/3 each; 2x2 block: alpha omega = 1/9, |c|^2 =",sp.simplify(sp.Abs(rho[0,1])**2),", det =",sp.simplify(rho[:2,:2].det()),", |c|^2/(alpha omega) = cos^2 phi =",sp.simplify(sp.Abs(rho[0,1])**2*9),"-> phi = 45 deg")
P("sum of the three principal 2x2 minors / (tr)^2 =",sp.simplify(sum(M.extract([i,j],[i,j]).det() for i,j in [(0,1),(1,2),(0,2)])/9),"(e2/tr^2 = 1/6, delta-free)")
# event of two H_delta
H=sp.Matrix([[1,sp.exp(-sp.I*d)],[sp.exp(sp.I*d),-1]])/sp.sqrt(2)
P("H_delta =",H,"; H^2 =",sp.simplify(H*H)," (involution), det H =",sp.simplify(H.det()))
proj=(sp.eye(2)+H)/2
P("projector (1+H)/2: alpha =",sp.simplify(proj[0,0]),"=cos^2(pi/8)=",math.cos(math.pi/8)**2,"; omega =",sp.simplify(proj[1,1]),"; |c|^2 =",sp.simplify(sp.Abs(proj[0,1])**2),"; det =",sp.simplify(proj.det()),"(pure)")
P("  Bloch vector n = (cos d, sin d, 1)/sqrt2: polar angle 45 deg (modulus 1/sqrt2 = cos 45), azimuth = delta = arg c. alpha omega =",sp.simplify(proj[0,0]*proj[1,1]),"= 1/8 not 2/9")
# numeric: any quantity of the 2x2 blocks equal to 2/9 or 8/9?
vals={'1/8':1/8,'1/2':.5,'1/18':1/18,'1/9':1/9}
P("quantities found in the triangle's 2x2 blocks:",vals,"-> none is 2/9, 8/9, 1/3 or 2/3 except the diagonal share 1/3 of rho=M/3 (trace normalisation) and Q=2/3.")
# ---------- Part 2(iii) BOT-277
P("\n== (iii) BOT-277: shares (1-u)/2,(1+u)/2")
uu=sp.symbols('u',real=True)
P("alpha omega = 2/9 ->",sp.solve(sp.Eq((1-uu**2)/4,sp.Rational(2,9)),uu))
P("alpha = 1/3 -> u =",sp.solve(sp.Eq((1-uu)/2,sp.Rational(1,3)),uu)," ; alpha = u fixed point:",sp.solve(sp.Eq((1-uu)/2,uu),uu))
P("root: 2 sqrt(alpha omega)=2/9... u:",[sp.nsimplify(x) for x in sp.solve(sp.Eq(sp.sqrt((1-uu**2)/4),sp.Rational(2,9)),uu)], " 2 sqrt(ab)=2/9 ->",sp.solve(sp.Eq(sp.sqrt(1-uu**2),sp.Rational(2,9)),uu))
# ---------- Part 3: fixed point and readings of the per-step angle
P("\n== Part 3: readings of 'angle per third = alpha omega'")
a=sp.symbols('a',positive=True)
P("per third alpha*omega, three thirds a tick: flux nu = 3 alpha omega = 3 a (1-a). nu = omega:",sp.solve(sp.Eq(3*a*(1-a),1-a),a),"; nu = 2/3 (put in):",sp.solve(sp.Eq(3*a*(1-a),sp.Rational(2,3)),a),"; delta=nu/3 = a(1-a)=2/9 ->",sp.solve(sp.Eq(a*(1-a),sp.Rational(2,9)),a))
P("clock alpha/omega = cot^2 psi = (1-u)/(1+u) = exp(-2 rapidity):",sp.simplify(((1-uu)/(1+uu)).subs(uu,sp.tanh(sp.Symbol('r')))).rewrite(sp.exp))
P("ruler (2 omega)^2 = (1+u)^2 ; clock*ruler = (1-u)(1+u) = 4 alpha omega: ",sp.simplify((1-uu)/(1+uu)*(1+uu)**2))
open('<local-path>','w').write('\n'.join(out))
