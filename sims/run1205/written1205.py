# Run 1205: the leftover of run 1204. Written at a tick = sum of the tick's three readings.
# Prediction: false parts (pitches a whole turn a tick away, let through weakly by the sum) give
# an error in the ratio growing as g^1.5 at fixed w/g; the rest was the window.
import numpy as np
def taper(x):
    x=np.clip(x,1e-12,1-1e-12); a=np.exp(-1/x); b=np.exp(-1/(1-x)); return a/(a+b)
def ratio(g,y,s,before,late,close):
    w=y*g; n0=int(before/g); n1=int(late/g); N=n0+n1
    t=(np.arange(N*s)-n0*s)/s
    turn=np.where(t>0,np.exp(-g*np.clip(t,0,None)),1.0)/s
    sig=np.exp(2j*np.pi*np.cumsum(turn)).reshape(N,s).mean(1)
    T=np.arange(N)-n0+1.0
    win=taper((T*g+before)/(0.5*before))*taper((late-T*g)/(late-close))
    return abs(np.sum(win*sig*np.exp(1j*w*T)))**2/abs(np.sum(win*sig*np.exp(-1j*w*T)))**2/np.exp(-2*np.pi*y)
print("ratio over the weight - 1, thirds summed, w/g = 1.5")
print("   g        window of run 1204     wider window (late end 700/g, closing from 60/g)     g^1.5 scale")
for g in [8e-3,4e-3,2e-3,1e-3,5e-4,2.5e-4]:
    print("  %.1e   %+.5f             %+.5f                                   %.2e"%(g,ratio(g,1.5,3,20,250,30)-1,ratio(g,1.5,3,30,700,60)-1,g**1.5))
print("w/g = 1.0, wider window:",["%.1e: %+.5f"%(g,ratio(g,1.0,3,30,700,60)-1) for g in (8e-3,2e-3,5e-4)])
print("\nhigh pitch: the ratio itself (not over the weight), thirds summed and 24 a tick summed")
print("   g        w/g   weight       thirds       24 a tick    thirds/g^2")
def raw(g,y,s):
    return ratio(g,y,s,30,400,60)*np.exp(-2*np.pi*y)
for y in [3.0,4.0]:
    for g in [4e-3,2e-3,1e-3,5e-4]:
        a=raw(g,y,3); b=raw(g,y,24); print("  %.1e   %.1f   %.2e   %.3e   %.3e   %.3f"%(g,y,np.exp(-2*np.pi*y),a,b,a/g**2))
