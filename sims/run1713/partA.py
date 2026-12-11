from common import *
res={}
s7,s8=sref(e(7)),sref(e(8))
for name,W in [("s7s8",s7*s8),("s8s7",s8*s7)]:
    order=[k for k in range(1,7) if W**k==sp.eye(8)][0]
    imgs=[W*T[i] for i in range(4)]
    perm=[ [j for j in range(4) if imgs[i]==T[j]] for i in range(4)]
    matter=set(MATTER)
    pres = all(tuple(int(x) for x in (W*vec(r))) in matter for r in MATTER)
    res[name]=dict(order=order,matter=pres,perm=perm)
    print(name,res[name])
# Lean P
Lean=sp.Matrix([[1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,1,0,-1],[0,0,0,0,0,0,1,-1]])
for name,W in [("s7s8",s7*s8),("s8s7",s8*s7)]:
    print(name,"==Lean P:",W==Lean," ==Lean P^-1:",W==Lean.inv())
# Lean P = (mirror7*mirror6)^2 with 0-based mirror i -> node i+1: = (s8*s7)^2 as matrices
print("(s8 s7)^2 == Lean:", (s8*s7)**2==Lean, " (s7 s8)^2==Lean:", (s7*s8)**2==Lean)
# A6: elements of W(A3) fixing copy 4 and preserving matter
a3=[e(7),e(8),-TH]
gens=[sref(x) for x in a3]
grp={tuple(sp.eye(8)):sp.eye(8)}; fr=[sp.eye(8)]
while fr:
    nf=[]
    for g in fr:
        for h in gens:
            n=h*g; k=tuple(n)
            if k not in grp: grp[k]=n; nf.append(n)
    fr=nf
print("|W(A3)|",len(grp))
matter=set(MATTER); cnt=0; fix4=0; order3=[]
for g in grp.values():
    ok=all(tuple(int(x) for x in (g*vec(r))) in matter for r in MATTER)
    f4 = g*T[3]==T[3]
    if ok and f4: fix4+=1
    o=[k for k in range(1,9) if g**k==sp.eye(8)][0]
    if o==3: order3.append((f4,ok))
print("matter-preserving & fixing copy4:",fix4,"; order-3 elements (fix copy4, preserves matter):",order3)
