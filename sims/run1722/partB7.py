import json, sympy as sp
k=sp.symbols('k')
P=json.load(open("polys_k.json"))
T1=206.768*80; T2=278208/16.817
polys={r:sp.sympify(P[str(r)]) for r in range(15)}
print("B7: P_r(k) at k=11,20,28 for r=0..14 (a polynomial for the residue r mod 15; only r=k mod 15 is the sequence)")
hit=[]
for r in range(15):
    row=[polys[r].subs(k,x) for x in (11,20,28)]
    print(r,[float(v) for v in row],"<- actual" if r in (11,5,13) else "")
    for x,v in zip((11,20,28),row):
        if x==20 and min(abs(float(v)/T1-1),abs(float(v)/T2-1))<1e-3: hit.append((r,v))
print("B7 hits at k=20 within 1e-3:",hit)
# nearest to T1 at k=20 ; also nonintegers
vals=sorted([(abs(float(polys[r].subs(k,20))/T1-1),r,float(polys[r].subs(k,20))) for r in range(15)])
print("closest at k=20:",vals[:3])
# also: P_5 real argument giving T1
x=sp.symbols('x'); 
sol=sp.nsolve(polys[5]-T1,k,20)
print("P_5(k)=16541.44 at k =",sol, " P_5(k)=T2 at",sp.nsolve(polys[5]-T2,k,20))
# symmetry P_{15-r}(k)=P_r(-k)
print("symmetry P_{15-r}(k)=P_r(-k):",all(sp.expand(polys[(15-r)%15]-polys[r].subs(k,-k))==0 for r in range(15)))
# A3 table
Vp={int(a):int(b) for a,b in json.load(open("vp660.json")).items()}
print("A3 differences k=8..29:",[Vp[i+1]-Vp[i] for i in range(8,30)])
print("A3 ratios:",[str(sp.Rational(Vp[i+1],Vp[i])) for i in range(8,30)])
# closed form in n for k=15n+r
n=sp.symbols('n')
for r in range(15):
    q=sp.factor(sp.expand(polys[r].subs(k,15*n+r)*1265625))
    print("r=%d: Vp_{15n+%d} ="%(r,r), sp.factor(q/ (15**8)) , "  [x 15^8/1265625 = 2025]")
