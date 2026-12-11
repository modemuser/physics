import numpy as np
def coeffs(G,t):
    q=np.exp(1j*t); c2t=np.cos(t)**2
    c3=-(G*c2t+(3*q-1/q)**2/4)
    c2=2*q**2*c2t*G+1.5*(q**2-1)**2
    c1=-q**2*(q**2*c2t*G+(q**2-3)**2/4)
    return [1,c3,c2,c1,q**4]
def ph(G,t): 
    r=np.roots(coeffs(G,t)); return np.sort(np.angle(r*np.exp(-0j)))
# check small-delta: phases relative to k=0 values
for t in [0.1,0.3,0.6,0.9,1.2]:
    d=1e-4
    p0=np.angle(np.roots(coeffs(3,t)))
    r=np.roots(coeffs(3-d,t)); p=np.angle(r)
    # match each root to k=0 phase
    print(t, np.round(np.sort(p0),4))
    for v in (-2*t, 2*t):
        pass
    sh=[]
    for x in p:
        # unwrap relative to nearest of +-2t
        base=min((-2*t,2*t),key=lambda b:abs(np.angle(np.exp(1j*(x-b)))))
        sh.append((round(base,3), np.angle(np.exp(1j*(x-base)))/d))
    print('  slope phi/delta:',sorted(sh))
