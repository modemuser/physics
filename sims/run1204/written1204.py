# Run 1204: calculate between ticks, write only at whole ticks.
# Outside turns once a tick; reader at rest until tick 0, then gains rapidity g a tick: e^{-g t}
# of a turn a tick. Inside: s readings a tick. Written at each whole tick, either
#  V1 the reading at the tick, or  V2/V3 the sum of the tick's s readings (over s).
# The written whole-tick numbers are split into the reader's pitches +w, -w.
import numpy as np
def taper(x):
    x=np.clip(x,1e-12,1-1e-12); a=np.exp(-1/x); b=np.exp(-1/(1-x)); return a/(a+b)
def ratio(g,y,s,mode,before=20.0,late=250.0):
    w=y*g; n0=int(before/g); n1=int(late/g); N=n0+n1
    t=(np.arange(N*s)-n0*s)/s
    turn=np.where(t>0,np.exp(-g*np.clip(t,0,None)),1.0)/s
    sig=np.exp(2j*np.pi*np.cumsum(turn)).reshape(N,s)
    wr=sig[:,-1] if mode=="value" else sig.mean(1)
    T=np.arange(N)-n0+1.0
    win=taper((T*g+before)/(0.5*before))*taper((late-T*g)/(late-30.0))
    return abs(np.sum(win*wr*np.exp(1j*w*T)))**2/abs(np.sum(win*wr*np.exp(-1j*w*T)))**2
print("ratio of the -w part to the +w part of what is written at whole ticks, over exp(-2 pi w/g)")
print("   g       w/g   V1 value at the tick   V2 sum of thirds   V3 sum of 24 a tick   sum of halves")
for g in [2e-3,5e-4,1e-4]:
    for y in [0.5,1.0,1.5]:
        wgt=np.exp(-2*np.pi*y)
        print("  %.0e   %.1f   %12.4e   %12.5f   %12.5f   %12.5f"%(g,y,ratio(g,y,3,"value")/wgt,ratio(g,y,3,"sum")/wgt,ratio(g,y,24,"sum")/wgt,ratio(g,y,2,"sum")/wgt))
print("at rest, the sum of a tick's readings: thirds %.1e, halves %.1e, whole %.1f"%(abs(np.exp(2j*np.pi*np.arange(1,4)/3).mean()),abs(np.exp(2j*np.pi*np.arange(1,3)/2).mean()),1.0))
