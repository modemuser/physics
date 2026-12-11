from common import *
C,T,th,orb,W,S=e8_setup()
out={}
for name,f in (("C",C),("W",W),("S",S)):
    out[name]=vp_seq(orb,f)
    print(name,[str(x) for x in out[name]][:10])
json.dump({k:[str(x) for x in v] for k,v in out.items()},open("partA.json","w"))
print("\nk, Vp_k(C), factorisation, Omega, ratio to prev, ratio W/C")
for k in range(1,31):
    v=out["C"][k-1]; 
    fa=sp.factorint(int(v)); om=sum(fa.values())
    sq=int(math.isqrt(int(v)))**2==int(v)
    print(k,v,fa,"Omega",om,"square" if sq else "", "ratio %s"%(sp.Rational(v,out["C"][k-2]) if k>1 else ""), "W/C",sp.Rational(out["W"][k-1],v), "S*C",sp.Rational(out["S"][k-1],v))
print("11,20,28:",out["C"][10],out["C"][19],out["C"][27])
print(sp.Rational(out["C"][19],out["C"][10]),float(sp.Rational(out["C"][19],out["C"][10])),float(sp.Rational(out["C"][27],out["C"][19])),float(sp.Rational(out["C"][27],out["C"][10])))
