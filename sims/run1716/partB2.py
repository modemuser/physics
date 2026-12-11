from common import *
def sref(a):
    a=sp.Matrix(a); return sp.eye(8)-a*(a.T*Cm)
e=lambda i: sp.Matrix([1 if j==i-1 else 0 for j in range(8)])
P=sref(e(7))*sref(e(8)); Pi=P.inv()
cp=[sp.eye(8)]
for j in range(1,30): cp.append(cp[-1]*T8)
best=[]
for j in range(1,30):
    Q=P*cp[j]*Pi
    for jp in range(30):
        kd=8-(Q-cp[jp]).rank()
        if kd>=3 or (kd>0 and jp==j): best.append((j,jp,kd))
print("(j,j',kernel dim) of P c^j P^-1 - c^j' with kernel>=3 or j'=j:",best)
# fixed space of P and which rho_k lie in it
Fix=(P-sp.eye(8)).nullspace(); print("dim Fix(P)",len(Fix))
fixed=[k for k in range(30) if P*orb[k]==orb[k]]; print("rho_k fixed by P:",fixed)
# the moved ones inside the day: 3-cycles
print("P rho_29 = rho_0?",P*orb[29]==orb[0]," P rho_0 = rho_1?",P*orb[0]==orb[1]," P rho_1=rho_29?",P*orb[1]==orb[29])
print("P rho_14 = rho_15?",P*orb[14]==orb[15],P*orb[15]==orb[16],P*orb[16]==orb[14])
# the six moved links span: A2 plane? Gram of rho_29,rho_0,rho_1 in C
print("Gram C of rho_29,rho_0,rho_1:",gram([orb[29],orb[0],orb[1]],Cm).tolist(),"det",gdet([orb[29],orb[0],orb[1]],Cm))
print("Gram W:",gram([orb[29],orb[0],orb[1]],Wm).tolist())
# P on rho_k sum: P(rho_29+rho_0+rho_1)=same; P's fixed combination: is e7,e8 related to rho differences
print("rho_0-rho_1 =",list(orb[0]-orb[1]),"rho_1-rho_29=",list(orb[1]-orb[29]))
# are s_e7,s_e8 related to reflections in rho_k - rho_k+1 ?  roots among differences
print("rho_29-rho_0 =",list(orb[29]-orb[0]),"rho_0-rho_1",list(orb[0]-orb[1]),"rho_1-rho_2",list(orb[1]-orb[2]))
