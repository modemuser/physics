import sympy as sp
f,b,v,U,m_,P=sp.symbols('f b v U m P',positive=True)
print("A1: coherent amplitude of a mixed event")
s=2*sp.sqrt(f*b)
print(" coherent sum of two orders sqrt f sqrt b + sqrt b sqrt f =",sp.simplify(sp.sqrt(f)*sp.sqrt(b)*2),"; squared =",sp.expand(s**2)," = 4fb")
print(" incoherent independent-draw count (unordered) = 2fb = s^2/2; vacuum (1/2,1/2): 2fb=1/2, 4fb=1; ratio count/vacuum = 4fb =",sp.simplify(2*f*b/sp.Rational(1,2)))
print("A2: place in a field, U = Phi; alpha=(1-U/2)/2, omega=(1+U/2)/2")
al=(1-U/2)/2; om=(1+U/2)/2
B=4*al*om; N=al/om; psi2=(2*om)**2
print(" B =",sp.simplify(B)," N=B/psi^2 ->",sp.simplify(B/psi2-N)==0)
print(" N series",sp.series(N,U,0,3))
print(" root of count sqrt(B) series",sp.series(sp.sqrt(B),U,0,4))
print("A3: exact composition in isotropic Schwarzschild: ds^2=-N^2dt^2+psi^4 dx^2, coordinate speed v")
Nn=(2-U)/(2+U); ps=1+U/2
vl=ps**2*v/Nn   # local speed as fraction of local light speed
rate=sp.sqrt(Nn**2-ps**4*v**2)
fl=(1+vl)/2; bl=(1-vl)/2
comp=Nn*2*sp.sqrt(fl*bl)
print(" rate - N*s(v_local) simplifies to 0:",sp.simplify(rate**2-comp**2)==0)
print(" light speed coordinate N/psi^2 vs alpha/(4 omega^3):",sp.simplify(Nn/ps**2-al/(4*om**3))==0)
ser=sp.series(rate,U,0,2).removeO()
ser=sp.series(ser,v,0,3).removeO()
print(" rate to first order in U, second in v:",sp.expand(ser)," (known 1 - Phi - v^2/2)")
print(" product (1-U)(1-v^2/2) agrees to first order in U and v^2:",sp.expand(sp.series(sp.series((1-U)*(1-v**2/2),U,0,2).removeO(),v,0,3).removeO()))
print(" s alone (root of the place count) at v=0:",sp.series(sp.sqrt(B),U,0,2).removeO()," -> no first-order dilation")
print("A4: dealt formula on a body's own shares")
f_=(1+v)/2; b_=(1-v)/2
for name,(x,y) in {"bits=f":(f_,b_),"bits=b":(b_,f_)}.items():
    # alpha=ticks=x, omega=bits=y: N = alpha/omega
    print(" ",name,": 4fb/(2 omega)^2 =",sp.simplify(4*x*y/(2*y)**2)," ; s =",sp.simplify(2*sp.sqrt(x*y)))
print(" ratio of those to s^2 : (1-v)/(1+v) vs 1-v^2 -> Doppler^2 is not time dilation")
print("A5: two-arrival toy: each arrival good with prob p=s; P(both)=s^2, P(one or more)=1-(1-s)^2;")
print("  coherent identity needs P(both)=4fb but independent draws give P(mixed)=2fb: factor 2 =", sp.simplify(4*f*b/(2*f*b)))
