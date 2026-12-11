import mpmath as mp
mp.mp.dps=50
def Einv(W,w):
    p=w*w; return mp.fsum(mp.binomial(W,L)*p**L*(1-p)**(W-L)/max(L,1) for L in range(W+1))
def rel(W,u):
    f=lambda u:1/(2*(1-u)/2*(1+u)/2*Einv(W,(1+u)/2)); return f(mp.mpf(u))/f(mp.mpf(0))
for W in (30,120,900,3600,27000):
    c1=mp.diff(lambda u:rel(W,u),0); print(W, mp.nstr(c1,8), 'off by', mp.nstr((c1-2)/2*100,4),'%')
