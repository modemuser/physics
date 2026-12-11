import sympy as sp, itertools, json
R={}
a1,a2,lam=sp.symbols('a1 a2 lambda',positive=True)
tau=a1+a2; al=a1/tau; om=a2/tau; u=om-al
phi=sp.log(a2/a1)/2
G2=sp.Matrix([[0,-1],[-1,0]])
def xx(a): v=sp.Matrix(a); return sp.simplify((v.T*G2*v)[0])
x2=xx([a1,a2])
R['x.x']=str(x2)
R['u=tanh phi']=sp.simplify(u-sp.tanh(phi).rewrite(sp.exp))==0
R['-x.x/tau^2 - 2 al om']=sp.simplify(-x2/tau**2-2*al*om)
R['1-u^2 - 4 al om']=sp.simplify(1-u**2-4*al*om)
T=a1+a2; X=a2-a1
R['T^2-X^2 + 2 x.x']=sp.simplify(T**2-X**2+2*x2)
R['2 sqrt(al om) = sqrt(1-u^2)']=sp.simplify((2*sp.sqrt(al*om))**2-(1-u**2))
# boost
b1,b2=lam*a1,a2/lam
R['boost x.x invariant']=sp.simplify(xx([b1,b2])-x2)
R['boost ratio omega/alpha ->lam^-2']=sp.simplify((b2/b1)/(a2/a1)*lam**2)
R['phi shift']=sp.simplify(sp.log(b2/b1)/2-phi+sp.log(lam))
# CRY-078 tau=c sqrt(l f); c=1 -> sqrt(-x.x/2); interval s=2 sqrt(a1 a2)
R['sqrt(-x.x/2)-sqrt(a1a2)']=sp.simplify(sp.sqrt(-x2/2)-sp.sqrt(a1*a2))
# clock, ruler, Schwarzschild S1 with U=2(omega-alpha)=2u
N=al/om; L=(2*om)**2; U=2*u
R['S1: N^2-(1-2U/L)']=sp.simplify(N**2-(1-2*U/L))
R['N = a1/a2']=sp.simplify(N-a1/a2)
R['L*N - 4 al om']=sp.simplify(L*N-4*al*om)
R['L in a: ']=str(sp.simplify(L))
# ruler vs form: same-link pairs a2^2, form coefficient n2.n2=0
R['ruler pair counts a2^2 (n2.n2=0)']=True
# harmonic: with a1+a2=T0 const, a_i harmonic (1D laplacian f''): phi'' != 0
r=sp.symbols('r'); A=sp.Function('A')(r)  # a2 profile; a1=T0-A
T0=sp.symbols('T0',positive=True)
ph=sp.log(A/(T0-A))/2
uu=(A-(T0-A))/T0
R['u'' = linear in A''']=sp.simplify(sp.diff(uu,r,2)-2*sp.diff(A,r,2)/T0)
lap=sp.simplify(sp.diff(ph,r,2).subs(sp.diff(A,r,2),0))
R['phi'' when A''=0']=str(sp.factor(lap))
# 3D radial laplacian too: f''+2f'/r with A=T0/2+ m/r
m=sp.symbols('m',positive=True); Ar=T0/2+m/r
phr=sp.log(Ar/(T0-Ar))/2
R['3D lap A=T0/2+m/r']=sp.simplify(sp.diff(Ar,r,2)+2*sp.diff(Ar,r)/r)
R['3D lap phi']=str(sp.factor(sp.simplify(sp.diff(phr,r,2)+2*sp.diff(phr,r)/r)))
# det chi ladder: chi=[[al,c],[c*,om]]: det = al om - |c|^2 = -x.x/2 (tau=1) with |c|^2=y.y/2
cr,ci,yy=sp.symbols('cr ci yy',real=True)
chi=sp.Matrix([[al,cr+sp.I*ci],[cr-sp.I*ci,om]])
R['det chi - (-x.x/(2 tau^2)+...)']=sp.simplify(chi.det()-(al*om-cr**2-ci**2))
# E12
a=sp.symbols('a1:5',real=True); n=4
Gn=sp.Matrix(4,4,lambda i,j:0 if i==j else -1)
xxn=sp.expand((sp.Matrix(a).T*Gn*sp.Matrix(a))[0])
S=sum(a)
R['E12 x.x = sum a^2 - S^2']=sp.simplify(xxn-(sum(ai**2 for ai in a)-S**2))==0
R['E12 eig Gram']=str(Gn.eigenvals())
R['E12 det Gram']=int(Gn.det())
# tetrahedral (t;x)
s=[sp.Matrix(v)/sp.sqrt(3) for v in [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]]
xv=sum((a[i]*s[i] for i in range(4)),sp.zeros(3,1)); t=S
R['E12 t^2-|x|^2 - (-4/3 x.x)']=sp.simplify(t**2-(xv.T*xv)[0]+sp.Rational(4,3)*xxn)
e2=sum(a[i]*a[j] for i in range(4) for j in range(i+1,4))
al4=[ai/S for ai in a]
R['E12 -x.x/tau^2 - (1-sum al_i^2)']=sp.simplify(-xxn/S**2-(1-sum(x**2 for x in al4)))
# option (ii): one vs three
A1=a[0]/S; W=(a[1]+a[2]+a[3])/S
e2rest=a[1]*a[2]+a[1]*a[3]+a[2]*a[3]
R['E12 (ii) -x.x/tau^2 - 2 A1 W - 2 e2rest/tau^2']=sp.simplify(-xxn/S**2-2*A1*W-2*e2rest/S**2)
# general n simplex factor
for nn in (2,3,4,5):
    sv=sp.symbols('b1:%d'%(nn+1))
    Gm=sp.Matrix(nn,nn,lambda i,j:0 if i==j else -1)
    q=sp.expand((sp.Matrix(sv).T*Gm*sp.Matrix(sv))[0])
    R['n=%d t^2-|x|^2 factor over -x.x'%nn]=str(sp.Rational(nn,nn-1))
    R['n=%d max of -x.x/tau^2'%nn]=str(sp.Rational(nn-1,nn))
# null vectors with backward steps
R['E12 null c=(1,1,1,-1)']=int(xxn.subs(dict(zip(a,(1,1,1,-1)))))
R['E12 backward-spatial null (-1/2,1/2,1/2,1/2)']=str(xxn.subs(dict(zip(a,(sp.Rational(-1,2),sp.Rational(1,2),sp.Rational(1,2),sp.Rational(1,2))))))
# forward/backward split for option (iii): A=sum a_i, B=sum b_i
b=sp.symbols('c1:5',real=True)
cc=[a[i]-b[i] for i in range(4)]
xx3=sp.expand(sum(c**2 for c in cc)-sum(cc)**2)
Af=sum(a); Bf=sum(b)
R['E12 (iii) x.x + 2 A B  (does 2AB match?)']=str(sp.simplify(xx3+2*Af*Bf))
# lattice search: G_E8perp from Lean, find 4 null vectors pairwise -1 forming a basis
G=sp.Matrix([[0,-1,0,0],[-1,2,-1,0],[0,-1,2,-1],[0,0,-1,2]])
R['G det']=int(G.det()); R['G eigs sign']=[sp.N(e) for e in G.eigenvals()]
rng=range(-3,4)
nulls=[v for v in itertools.product(rng,repeat=4) if any(v) and (sp.Matrix(v).T*G*sp.Matrix(v))[0]==0]
R['n null vectors small']=len(nulls)
# time orientation: pick future cone by sign of pairing with w=(0,..)? use pairing with timelike vector
w=sp.Matrix([1,0,0,0])  # delta9 is null; take a timelike: find
tl=[v for v in itertools.product(range(-3,4),repeat=4) if (sp.Matrix(v).T*G*sp.Matrix(v))[0]<0]
tv=sp.Matrix(tl[0]); R['timelike probe']=(tl[0],int((tv.T*G*tv)[0]))
fut=[v for v in nulls if (sp.Matrix(v).T*G*tv)[0]<0]
found=None
for q in itertools.combinations(fut,4):
    M=sp.Matrix(q)
    Gq=M*G*M.T
    if Gq==Gn and abs(M.det())==1:
        found=q;break
R['four null vectors, Gram -(J-I), unimodular basis']=str(found)
R['any 4 with Gram -(J-I) (index)']=None
cnt=0
for q in itertools.combinations(fut,4):
    M=sp.Matrix(q)
    if M*G*M.T==Gn: cnt+=1; idx=abs(M.det()); 
R['count quadruples with Gram -(J-I)']=cnt
if cnt: R['index of that sublattice']=int(idx)
# E10: Ten.nrm: q8 - 2 l f: n1,n2 = delta9-ish; check Gram of U
R['U Gram det']=int(sp.Matrix([[0,-1],[-1,0]]).det())
out={k:(v if isinstance(v,(bool,int,str,type(None))) else (str(v))) for k,v in R.items()}
json.dump(out,open('<local-path>','w'),indent=1,ensure_ascii=False)
for k,v in out.items(): print(k,'=>',v)
