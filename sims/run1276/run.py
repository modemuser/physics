import json, sympy as sp
from math import log, log2
h_s = sp.Rational(3,4)*sp.log(3,2)          # heat per NOR of two fair bits = 2 - H(1/4)
r_s = 2 - h_s                                 # H(1/4)
# P3: derive from the NOR truth table exactly
p1 = sp.Rational(1,4)
Hout = -(p1*sp.log(p1,2)+(1-p1)*sp.log(1-p1,2))
assert sp.simplify(Hout - r_s)==0
h=float(h_s); r=float(r_s)
out={"h":h,"r":r,"h_closed":"(3/4)log2(3)","r_closed":"2-(3/4)log2(3)"}
# run 613: N_t firing at tick t = 2^(t-1); heat cumulative h*sum; readable r*N_t (firing count)
rows613=[]
for t in range(1,61):
    n=2**(t-1); S=2**t-1
    share=h*S/(h*S+r*n)
    rows613.append((t,t*log(2),share))
out["613"]={"efold10":rows613[9][1],"efold60":rows613[59][1],"share1_3":[x[2] for x in rows613[:3]],"share10":rows613[9][2],"share60":rows613[59][2]}
lim613=2*h_s/(h_s+2); out["613"]["limit_closed"]="2h/(h+2)"; out["613"]["limit"]=float(lim613)
out["613"]["ticks_for_60_efolds"]=60/log(2)
# run 614: N nodes, heat H cumulative; clock c=min(1,r*N/H) (1 when H=0); N+=c*N; H+=h*c*N(old)
N=1.0;H=0.0;cum=0.0;rows=[]
for t in range(1,400):
    c=1.0 if H==0 else min(1.0,r*N/H)
    Nn=N*(1+c); H+=h*c*N
    share=H/(H+r*Nn); cum+=log(1+c)
    rows.append((t,c,share,log(1+c),log(Nn)))
    N=Nn
    if N>1e300: break
out["614"]={"clock_t1_2_3_5_10":[rows[i-1][1] for i in (1,2,3,5,10)],
 "share_t1_2_3_5_10":[rows[i-1][2] for i in (1,2,3,5,10)],
 "locked_clock":rows[100][1],"locked_share":rows[100][2],"locked_growth":rows[100][3],
 "first_tick_ln N>=60":next(x[0] for x in rows if x[4]>=60),
 "min_clock_all_ticks":min(x[1] for x in rows),"min_growth_all_ticks":min(x[3] for x in rows),"ticks_run":len(rows)}
out["614"]["closed"]={"clock":"(2-h)/h","growth":"ln(2/h)","share":"h/2"}
out["614"]["closed_num"]={"clock":float(r_s/h_s),"growth":float(sp.log(2/h_s)),"share":float(h_s/2)}
# stability: x=H/N, x'=(x+h c)/(1+c), c=r/x for x>r (c<1); derivative at x=h
x=sp.symbols('x',positive=True); c=r_s/x
xp=(x+h_s*c)/(1+c); d=sp.simplify(sp.diff(xp,x).subs(x,h_s))
out["614"]["fixed_point_H_over_N"]="h"; out["614"]["derivative_at_fixed_point"]=float(d)
out["614"]["derivative_closed"]=str(sp.simplify(d))
# exact check that x=h is fixed, c<1 needs r<h
out["r_lt_h"]=bool(r<h)
# clock >=1 cap region: c=1 while r*N>=H
out["614"]["closed_check_fixed"]=sp.simplify(xp.subs(x,h_s)-h_s)==0
json.dump(out,open("results.json","w"),indent=1,default=str)
print(json.dumps(out,indent=1,default=str))
