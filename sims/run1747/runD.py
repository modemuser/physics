from fractions import Fraction as F
import itertools
P={"lep":F(1,2),"down":F(3,5),"up":F(5,6)}
D={"lep":F(2,9),"down":F(1,9),"up":F(2,27)}
G={"p":lambda p:p,"1-p":lambda p:1-p,"p(1-p)":lambda p:p*(1-p),"p^2":lambda p:p*p,"(1-p)^2":lambda p:(1-p)**2,
   "1/p":lambda p:1/p,"1/(1-p)":lambda p:1/(1-p),"p/(1-p)":lambda p:p/(1-p),"(1-p)/p":lambda p:(1-p)/p,"1":lambda p:F(1),
   "2p-1":lambda p:2*p-1,"1/(2p-1+1)":lambda p:1/(2*p),"1/(3p-1)":lambda p:1/(3*p-1)}
n=0
for gn,g in G.items():
    c=[D[k]/g(P[k]) for k in P]; n+=1
    print(f"delta = c * {gn:10s}: c = {[str(x) for x in c]}", "ONE RULE" if len(set(c))==1 else "")
# also with p = (3,2,... ) alternatives for down/up (3/4 up; 2/3 down) and mixed-event rule
alts=[{"lep":F(1,2),"down":F(3,5),"up":F(3,4)},{"lep":F(1,2),"down":F(2,3),"up":F(5,6)},{"lep":F(1,2),"down":F(3,5),"up":F(7,9)}]
for P2 in alts:
    for gn,g in G.items():
        n+=1
        try: c=[D[k]/g(P2[k]) for k in P2]
        except ZeroDivisionError: continue
        if len(set(c))==1: print("ONE RULE",P2,gn,c)
print("forms tried",n)
