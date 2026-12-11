import numpy as np, json
from lib import Net, U
import parta
rng=np.random.default_rng(12962)
def lapback(net,st,tape):
    # undo one lap F given the tape of its wall: ticks P-1 .. 0
    p,q,r=st
    for j in range(net.P-1,-1,-1):
        p,q,r=net.back(p,q,r,tape if j==0 else None)
    return p,q,r
out=[]
for L,SH,P in [(4,[-1,1,-1],4),(4,[-1,1,-1],5),(5,[-1,1,-1],5),(6,[-1,1,-1],7),(5,[-1,1,-1],3)]:
    net=Net(L,SH,P); n=3*L
    R,sizes=parta.recurrent(net); forget=len(sizes)-2
    # tape bit over all recurrent states (value of r_0 before the wall)
    p,q,r=net.unkey(R); tp=((r&net.wb)>>U(net.w)).astype(int)
    pr=tp.mean()
    # lossless back on R: F^-1 via tape exact
    ta=[]; st=net.F(p,q,r,ta); bk=lapback(net,st,ta[0])
    ok_R=bool((bk[0]==p).all() and (bk[1]==q).all() and (bk[2]==r).all())
    # from a flipped state: run T laps with tapes, rebuild all the way back to the flipped state; compare with clean past
    M=2000; idx=rng.integers(0,len(R),M); x=net.unkey(R[idx]); b=rng.integers(0,n,M)
    f=[v.copy() for v in x]
    for sl in range(3):
        m=(b//L)==sl; f[sl][m]^=(U(1)<<(b[m]%L).astype(U))
    T=forget+3
    s=tuple(f); tapes=[]
    for _ in range(T):
        t=[]; s=net.F(*s,t); tapes.append(t[0])
    c=tuple(x); ctapes=[]
    for _ in range(T):
        t=[]; c=net.F(*c,t); ctapes.append(t[0])
    bs=s
    for i in range(T-1,-1,-1): bs=lapback(net,bs,tapes[i])
    ok_f=bool((bs[0]==f[0]).all() and (bs[1]==f[1]).all() and (bs[2]==f[2]).all())
    # does the tape show the flip: any differing tape bit over T laps vs clean
    diff=np.zeros(M,dtype=bool); nd=np.zeros(M,dtype=int)
    for i in range(T): d=(tapes[i]!=ctapes[i]); diff|=d; nd+=d
    merged=(s[0]==c[0])&(s[1]==c[1])&(s[2]==c[2])
    # tape + final state needed? rebuild from state only is impossible when merged (two pasts, one state): tape tells which
    d=dict(L=L,SH=SH,P=P,R=int(len(R)),forget_laps=forget,tape_share_of_ones_over_R=float(pr),
      back_one_lap_exact_on_R_with_true_tape=ok_R,flipped_runs=M,T_laps=T,rebuild_flipped_past_exact=ok_f,
      frac_tape_differs_from_clean=float(diff.mean()),mean_tape_diffs=float(nd.mean()),frac_merged_after_T=float(merged.mean()),
      frac_merged_with_zero_tape_difference=float((merged&~diff).mean()),
      raw_tape_bits_per_lap=1,raw_tape_bits_per_L_ticks=L/P)
    out.append(d); print(d,flush=True)
json.dump(out,open('partt.json','w'),indent=1)
