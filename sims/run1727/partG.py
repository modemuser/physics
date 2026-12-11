import json, math, numpy as np, sympy as sp
from scipy.optimize import brentq
V=json.load(open('../run1722/vp660.json')); ks=list(range(8,121)); v=np.array([int(V[str(k)]) for k in ks],float)
TK=3477.4728371046  # Koide(Q=2/3, delta=2/9 exact) tau/e (derived from the model's 2/9 and Koide; guide)
MK=206.77031597
# pair density near tau/e
lr=[]
for i in range(len(ks)):
    for j in range(i+1,len(ks)): lr.append(math.log(v[j]/v[i]))
lr=np.array(lr); print("pairs",len(lr))
c0=math.log(TK); dens=np.sum(np.abs(lr-c0)<0.5)/1.0
print("pairs with |ln r - ln 3477.47|<0.5:",np.sum(np.abs(lr-c0)<0.5)," density per unit ln:",dens)
for w in (3.7e-5,1e-4,1.2e-4,1e-3):
    print(f"window +-{w}: expected strays {dens*2*w:.4f}; actual pairs:", [(ks[i],ks[j]) for i in range(len(ks)) for j in range(i+1,len(ks)) if abs(v[j]/v[i]/TK-1)<w])
print("pairs within 1e-3 of 3477.47 or 3477.2 in k<=30:",[(ks[i],ks[j]) for i in range(len(ks)) for j in range(i+1,len(ks)) if ks[j]<=30 and abs(v[j]/v[i]/TK-1)<1e-3])
c1=math.log(MK); print("mu/e (Koide-2/9) pairs density",np.sum(np.abs(lr-c1)<0.5))
print("pairs within 1e-2 of 206.7703:",[(ks[i],ks[j],round(v[j]/v[i],4)) for i in range(len(ks)) for j in range(i+1,len(ks)) if abs(v[j]/v[i]/MK-1)<1e-2])
# Q over triples with hierarchy like the leptons
cnt=tot=0
def Q(a,b,c): return (a+b+c)/(math.sqrt(a)+math.sqrt(b)+math.sqrt(c))**2
for i in range(len(ks)):
    for j in range(i+1,len(ks)):
        for l in range(j+1,len(ks)):
            r=v[l]/v[i]
            if 1000<r<10000 and 100<v[j]/v[i]<400:
                tot+=1
                if abs(Q(v[i],v[j],v[l])-2/3)<4.6e-4: cnt+=1
print("triples with top/bottom in (1e3,1e4) and mid/bottom in (100,400):",tot," of them |Q-2/3|<4.6e-4:",cnt)
# smooth-law Koide positions
k=sp.symbols('k'); P=json.load(open('../run1722/polys_k.json'))
Pbar=sum(sp.sympify(P[str(r)],locals={'k':k}) for r in range(15))/15
f=sp.lambdify(k,Pbar)
for (a,b) in ((11,28),(10.786,28.036)):
    pa,pb=f(a),f(b)
    km=brentq(lambda x:Q(pa,x,pb)-2/3,pa*1.01,pb*0.99); k2=brentq(lambda t:f(t)-km,a+1,b-1)
    print(f"Pbar ends at k=({a},{b}): values {pa:.3f},{pb:.3f}; Koide middle {km:.3f} at k2={k2:.4f}")
# leading-law and offset-law (k+a)^8/1265625 with ends 11,28
for a in (0,-1.4017):
    g=lambda t:((t+a)**8)/1265625
    pa,pb=g(11),g(28)
    km=brentq(lambda x:Q(pa,x,pb)-2/3,pa*1.0001,pb*0.9999); k2=(km*1265625)**(1/8)-a
    print(f"law (k+{a})^8: ends {pa:.3f},{pb:.3f}; Koide middle {km:.3f}, k2={k2:.4f}")
# Q of Pbar at integer 11,20,28
print("Pbar(11,20,28)=",[float(f(x)) for x in (11,20,28)],"Vp",[80,16625,278208])
