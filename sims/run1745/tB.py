import numpy as np, itertools, json
from math import *
w=2*pi/3
def Qm(m): m=np.array(m); return m.sum()/np.sqrt(m).sum()**2
def fit(m,order=(0,1,2),signs=(1,1,1)):
    """m_j assigned to j=order; sigma_j = s_j sqrt(m)/sqrt(M0); returns M0,A,delta (delta in (-pi,pi])"""
    r=np.array([signs[k]*sqrt(m[order[k]]) for k in range(3)])
    s=r.sum()/3            # sqrt(M0)
    sig=r/s
    c=sum(sig[j]*np.exp(-1j*w*j) for j in range(3))*2/3   # = A e^{i delta}
    return s*s,abs(c),np.angle(c)
lept=[0.51099895,105.6583755,1776.86]   # MeV, from memory
print("lepton Q",Qm(lept))
res={}
for o in itertools.permutations(range(3)):
    M0,A,d=fit(lept,o); print("order",o,"M0",round(M0,3),"A",round(A,5),"delta",round(d,5), "A/sqrt2",round(A/sqrt(2),5))
# pick lepton convention: ordering with delta=+0.2222 
def delta_of(m,order): return fit(m,order)[2]
conv=[o for o in itertools.permutations(range(3)) if abs(delta_of(lept,o)-2/9)<5e-3][0]
print("lepton ordering giving delta~2/9:",conv, delta_of(lept,conv))
sets={
 "MSbar low (conv. scales: u,d,s at 2GeV; c(mc), b(mb), t)": dict(up=[2.16,1273,172570],down=[4.70,93.5,4183]),
 "MSbar at M_Z (from memory, rough)": dict(up=[1.27,619,171700],down=[2.90,55.0,2890]),
 "pole-ish c,b,t (from memory) with light at 2GeV": dict(up=[2.16,1670,172690],down=[4.70,93.5,4780]),
}
rows=[]
for nm,s in sets.items():
    print("\n==",nm)
    for typ in ("up","down"):
        m=s[typ]; Q=Qm(m)
        M0,A,d=fit(m,conv)
        print(f"{typ}: Q={Q:.4f}  A={A:.4f} (A/sqrt2={A/sqrt(2):.4f}, A^2={A*A:.4f}, A^2/2-1={A*A/2-1:+.4f}) delta={d:.4f} rad (delta/(2/9)={d/(2/9):.3f}; *27/2={d*27/2:.3f}) M0={M0:.4g}")
        rows.append((nm,typ,Q,A,d))
json.dump(rows,open("tB_fit.json","w"),indent=1)
# candidates
def masses(M0,A,d): 
    return np.array([M0*(1+A*cos(d+w*j))**2 for j in range(3)])
def sig_order(m,order): return m
print("\n=== candidate tests: for each, fix (A,delta) predicted; compare the two mass RATIOS to the data (scale-free); also Q")
def ratios(m): # sorted ascending: m2/m1, m3/m2 
    m=sorted(m); return m[1]/m[0],m[2]/m[1]
def test(nm,A,d):
    # masses as sigma^2 (sigma may be negative; mass = sigma^2); sort
    m=masses(1,A,d); rr=ratios(m); Q=m.sum()/np.abs(1+A*np.cos(d+w*np.arange(3))).sum()**2
    return rr,Q
gaps={"E9":-1/5,"E13":4/21,"E18":-1/26,"E25":6/73,"E38":72/1711}
cands=[]
sq2=sqrt(2)
for typ in ("up","down"):
    dat=sets["MSbar low (conv. scales: u,d,s at 2GeV; c(mc), b(mb), t)"][typ]; rd=ratios(dat); Qd=Qm(dat)
    print(f"\n--- {typ}: data ratios (m2/m1, m3/m2) = ({rd[0]:.1f}, {rd[1]:.1f}), Q={Qd:.4f}")
    C=[]
    # (i) A=sqrt2, delta: lepton delta 2/9; multiples of 2/27 k=1..6 (+ both signs of delta); shifts by gaps
    for k in range(1,7): C.append((f"(i) A=sqrt2 delta={k}*2/27",sq2,k*2/27))
    for r,g in gaps.items():
        C.append((f"(i) A=sqrt2 delta=2/9+gap({r}={g:+.4f})",sq2,2/9+g))
        C.append((f"(i) A=sqrt2 delta=2/9*(1+gap({r}))",sq2,2/9*(1+g)))
    # (ii) amplitude by gap, delta = 2/9 (lepton)  [A^2=2(1+gap)], both signs of gap
    for r,g in gaps.items():
        for sg in (+1,-1):
            if 2*(1+sg*g)>0: C.append((f"(ii) A^2=2(1{sg:+d}*gap {r}) delta=2/9",sqrt(2*(1+sg*g)),2/9))
    # (iii) colour
    for Aa,Al in ((6,"A^2=6"),(2/3,"A^2=2/3")):
        for dd,dl in ((2/9*3,"3*2/9"),(2/9/3,"2/9/3=2/27"),(2/9,"2/9")):
            C.append((f"(iii) {Al} delta={dl}",sqrt(Aa),dd))
    for nm,A,d in C:
        rr,Q=test(nm,A,d); 
        dev=[rr[0]/rd[0]-1, rr[1]/rd[1]-1]
        cands.append((typ,nm,A,d,Q,rr,dev))
        print(f"{nm:52s} Q={Q:.4f} (dQ={Q-Qd:+.3f}) ratios=({rr[0]:.1f},{rr[1]:.1f}) dev=({dev[0]:+.2f},{dev[1]:+.2f})")
json.dump([(a,b,c,d,e,list(f),g) for a,b,c,d,e,f,g in cands],open("tB_cands.json","w"),indent=1)
print("number of candidates per type:",len(cands)//2)
# Q-only list for (ii): Q=(2+gap')/3
print("\nQ_quark=(1+A^2/2)/3 for A^2=2(1+s*gap):")
for r,g in gaps.items(): print(r,f"gap={g:+.4f}", "Q(+gap)=%.4f Q(-gap)=%.4f"%((2+g)/3,(2-g)/3))
