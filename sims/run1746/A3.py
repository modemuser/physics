# run 1746 A(iii): two light packets crossing at 90 deg; P=(psi1+psi2)^2 = psi1^2+psi2^2 + 2 psi1 psi2. Cross-term in time. Scalar amplitude (polarisation factor e_a e_b irrelevant to norms up to O(1) cos factor: same-helicity e's non-orthogonal: noted).
import numpy as np, json, os
HERE=os.path.dirname(os.path.abspath(__file__))
L=96; N=L
g=np.arange(N)-N//2
X,Y,Z=np.meshgrid(g,g,g,indexing='ij')
kk=2*np.pi*np.fft.fftfreq(N)
KX,KY,KZ=np.meshgrid(kk,kk,kk,indexing='ij')
om=0.5*np.arccos(np.cos(KX)*np.cos(KY)*np.cos(KZ))
def packet(k0,r0,sig):
    k0=np.array(k0)
    # build in x-space, multiply by plane wave
    env=np.exp(-((X-r0[0])**2+(Y-r0[1])**2+(Z-r0[2])**2)/(2*sig**2))
    return env*np.exp(1j*(k0[0]*X+k0[1]*Y+k0[2]*Z))
def evolve(psi,t): return np.fft.ifftn(np.fft.fftn(psi)*np.exp(-1j*om*t))
def run(k0m,sig,d=28):
    k1=[0,0,k0m]; k2=[k0m,0,0]
    # group velocity ~ ; compute
    def gv(k):
        h=1e-6; k=np.array(k,float); v=[]
        f=lambda q:0.5*np.arccos(np.prod(np.cos(q)))
        for i in range(3):
            e=np.zeros(3); e[i]=h; v.append((f(k+e)-f(k-e))/(2*h))
        return np.array(v)
    v1=gv(k1)[2]; T=d/v1
    p1=packet(k1,[0,0,-d],sig); p2=packet(k2,[-d,0,0],sig)
    rows=[]
    for frac in np.linspace(0,2,17):
        t=frac*T
        a=evolve(p1,t); b=evolve(p2,t)
        P1=a*a; P2=b*b; C=2*a*b
        nS=np.sum(np.abs(P1+P2)**2); nC=np.sum(np.abs(C)**2); nT=np.sum(np.abs(P1+P2+C)**2)
        n1=np.sum(np.abs(P1)**2); n2=np.sum(np.abs(P2)**2)
        rows.append((t,n1,n2,nS,nC,nT))
    return np.array(rows),T,v1
res={}
for k0m,sig in ((0.4,10),(0.4,14),(0.6,10)):
    rows,T,v1=run(k0m,sig)
    t=rows[:,0]; 
    intC=np.trapezoid(rows[:,4],t); intS=np.trapezoid(rows[:,3],t)
    pk=rows[:,4].max()/rows[:,3].max()
    print('k0=%.1f sigma=%d (k sigma=%.1f) v=%.3f T_cross=%.1f : peak |cross|^2/|P1+P2|^2(at peak) = %.3f ; time-integral cross / sum = %.3f ; cross norm at t=0: %.2e, t=2T: %.2e (sum %.2e)'%(k0m,sig,k0m*sig,v1,T,pk,intC/intS,rows[0,4]/rows[0,3],rows[-1,4]/rows[-1,3],rows[-1,3]/rows[0,3]))
    print('   t/T, |cross|^2/|sum|^2 :',' '.join('%.2f:%.2f'%(r[0]/T,r[4]/r[3]) for r in rows))
    res['k%.1f_s%d'%(k0m,sig)]=rows.tolist()
json.dump(res,open(os.path.join(HERE,'A3.json'),'w'))
