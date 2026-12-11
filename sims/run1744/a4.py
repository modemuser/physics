from c44 import *
rng=np.random.default_rng(5)
n=2**16
print("Spectrum of the dealt phase sequence a(t)=exp(i m floor(t q + rho)), irrational q: main line at m q and its weight vs sinc^2(m/2)")
for q in (1/np.sqrt(2),2/9*1.0000123,0.381966):
    for m in (0.3,np.pi/2,np.pi):
        rho=rng.random(); t=np.arange(n); a=np.exp(1j*m*np.floor(t*q+rho))
        F=np.fft.fft(a)/n; fr=2*np.pi*np.fft.fftfreq(n)
        # weight in a window around m q (mod 2pi) of half-width 2pi/200
        def wt(f0,hw=0.02): d=np.angle(np.exp(1j*(fr-f0))); return (abs(F[abs(d)<hw])**2).sum()
        print(" q=%.5f m=%.4f: weight at +m q %.4f, at -m q %.4f, predicted sinc^2(m/2)=%.4f (two lines at m=pi: each 4/pi^2=0.4053)"%(q,m,wt(m*q),wt(-m*q),(np.sin(m/2)/(m/2))**2))
# m = pi in K form
q=Fr(2,9); wd=word(q); k=np.array([.3,.2,.1]); U=U0(k); W=(np.cos(np.pi)*np.eye(16)-np.sin(np.pi)*Kr)@U
M=np.eye(16)
for e in wd: M=(W if e else U)@M
print("m=pi: M - (-1)^count U^r =",abs(M-(-1)**sum(wd)*np.linalg.matrix_power(U,len(wd))).max())
