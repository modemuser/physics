# Run 1203: the tick's own turn as the signal. Outside turns once a tick. A reader at rest until
# tick 0, then gaining rapidity g a tick, reads it s times a tick (s = 1 whole ticks, 2 halves,
# 3 thirds, ...). Per reading the outside has turned (1/s) e^{-g t} of a turn (t in ticks, 0
# before the start). Parts at the reader's steady pitches +w and -w; ratio of sizes squared.
import numpy as np
def taper(x):
    x=np.clip(x,1e-12,1-1e-12); a=np.exp(-1/x); b=np.exp(-1/(1-x)); return a/(a+b)
def ratio(g,y,s,before=20.0,late=250.0):
    w=y*g
    t=np.arange(int(-before/g*s),int(late/g*s)+1)/s          # reader's time in ticks, s readings a tick
    turn=np.where(t>0,np.exp(-g*np.clip(t,0,None)),1.0)/s    # turns of the outside per reading
    ph=2*np.pi*np.cumsum(turn)
    win=taper((t*g+before)/(0.5*before))*taper((late-t*g)/(late-30.0))
    sig=np.exp(1j*ph)
    plus=np.sum(win*sig*np.exp(-1j*w*t)); minus=np.sum(win*sig*np.exp(1j*w*t))
    return abs(minus)**2/abs(plus)**2
g=2e-3
print("reader gains g = %.0e a tick; ratio of the -w part to the +w part, sizes squared"%g)
print("  w/g   exp(-2 pi w/g)   whole ticks   halves       thirds       quarters     w over a turn")
for y in [0.5,1.0,1.5,2.0]:
    r=[ratio(g,y,s) for s in (1,2,3,4)]
    print("  %.1f   %.4e   %.4e   %.4e   %.4e   %.4e   %.2e"%(y,np.exp(-2*np.pi*y),r[0],r[1],r[2],r[3],y*g/(2*np.pi)))
print("other gains, thirds, w/g = 1: ratio over the weight:",[round(ratio(gg,1.0,3)/np.exp(-2*np.pi),4) for gg in (5e-4,2e-3,1e-2)])
print("the readings of a turn at rest: whole ticks",np.round(np.exp(2j*np.pi*np.arange(3)),3)," halves",np.round(np.exp(1j*np.pi*np.arange(4)),3)," thirds",np.round(np.exp(2j*np.pi*np.arange(3)/3),3))
