import itertools, cmath, math
from fractions import Fraction as F
from collections import Counter
def cyc_of(step,s):
    seen={};orb=[]
    while s not in seen: seen[s]=len(orb);orb.append(s);s=step(s)
    return orb[seen[s]:]
def net(L):
    def step(s):
        a=s[:3];b=s[3:]
        return (1-a[2],1-a[0],1-a[1])+tuple([int(not(b[-1] or a[2]))]+[1-b[i-1] for i in range(1,L)])
    return step
for L in (5,7,4,6):
    st=net(L);n=3+L;bas=Counter();cyc={}
    for s in itertools.product([0,1],repeat=n):
        c=cyc_of(st,s);k=min(c);bas[k]+=1;cyc[k]=c
    for k,c in cyc.items():
        P=len(c)
        if P<4:continue
        Z=[];al=[]
        for i in range(n):
            x=[q[i] for q in c];al.append(str(F(sum(x),P)))
            Z.append(sum(b*cmath.exp(-2j*math.pi*t/6) for t,b in enumerate(x))/P if P==6 else None)
        print('arm',L,'basin',bas[k],'period',P,'alphas',al)
        if P==6 and L in (5,7):
            lag=lambda a,b: round(math.degrees(cmath.phase(Z[b]/Z[a])),1) if abs(Z[a])>1e-9 and abs(Z[b])>1e-9 else None
            loops=[(0,1),(1,2),(2,0)]+[(3+i,3+(i+1)%L) for i in range(L)]
            print('   lags (deg) along the loops:',[(a,b,lag(a,b)) for a,b in loops])
        break
