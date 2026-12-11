# Run 1202: the wall's weight exp(-2 pi w/g) from the pull on a line, on whole ticks.
# Reader gains rapidity g a tick. A steady signal of one sense of turning reaches it with pitch
# P e^{-g n} at tick n (n from -n1 to n2); phase = sum of the pitches. Its parts at the reader's
# own steady pitches +w and -w, sizes squared, ratio against exp(-2 pi w / g).
import numpy as np
def taper(x):                      # smooth step 0 -> 1 on [0,1]
    x=np.clip(x,1e-12,1-1e-12); a=np.exp(-1/x); b=np.exp(-1/(1-x)); return a/(a+b)
def ratio(g,y,blue,real=False,late=250.0):
    w=y*g                          # reader's pitch; the signal has pitch w at tick 0
    n=np.arange(int(-blue/g),int(late/g)+1,dtype=float)
    pitch=w*np.exp(-g*n); phase=np.cumsum(pitch)
    win=taper((n*g+blue)/(0.45*blue))*taper((late-n*g)/(late-8.0))
    sig=np.cos(phase) if real else np.exp(1j*phase)
    plus=np.sum(win*sig*np.exp(-1j*w*n)); minus=np.sum(win*sig*np.exp(1j*w*n))
    return abs(minus)**2/abs(plus)**2, pitch.max()
print("W1  fine ticks, g = 2e-5 a tick; the signal traced back 'blue' e-foldings")
print("    w/g   exp(-2 pi w/g)   blue=6       blue=8       blue=10      highest pitch at blue=10 (turns a tick)")
for y in [0.25,0.5,1.0,1.5,2.0]:
    r=[ratio(2e-5,y,b) for b in (6,8,10)]
    print("    %.2f   %.4e   %.4e   %.4e   %.4e   %.3f"%(y,np.exp(-2*np.pi*y),r[0][0],r[1][0],r[2][0],r[2][1]/(2*np.pi)))
print("W2  coarser ticks, blue = 10, w/g = 1: ratio over exp(-2 pi), and the highest pitch needed (turns a tick; above 0.5 cannot be on ticks)")
for g in [2e-5,1e-4,2e-4,4e-4,1e-3,3e-3]:
    r,p=ratio(g,1.0,10); print("    g = %.0e: ratio/weight %.4f ; highest pitch %.3f"%(g,r/np.exp(-2*np.pi),p/(2*np.pi)))
print("    late end of the window moved (w/g = 1, 2; g = 2e-5): ratio/weight",[round(ratio(2e-5,y,8,late=L)[0]/np.exp(-2*np.pi*y),4) for y in (1.0,2.0) for L in (45.0,70.0,100.0)])
print("W3  a signal that is a plain number going up and down (no sense of turning): ratio")
for y in [0.5,1.0,2.0]: print("    w/g = %.1f: %.12f"%(y,ratio(2e-5,y,8,real=True)[0]))
print("W2b traced back only 6 e-foldings, w/g = 1: ratio/weight and highest pitch (turns a tick)")
for g in [1e-3,3e-3,6e-3,1e-2,2e-2]:
    r,p=ratio(g,1.0,6); print("    g = %.0e: %.4f ; %.3f"%(g,r/np.exp(-2*np.pi),p/(2*np.pi)))
