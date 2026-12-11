from lib14 import *
rng=np.random.default_rng(5)
one=np.array([1.,0,0,0])
def nmap(n,u=U0):
    # n'' = u n u^-1 as quaternion
    q=np.r_[0,n]; ubar=np.r_[u[0],-u[1:]]
    return Q(Q(u,q),ubar)[1:]
for n in [(1,0,0),(0,1,0),(0,0,1)]:
    print('n_orig',n,'-> n\'\' = u n u^-1 =',np.round(nmap(np.array(n,float)),6))
# frame equivalence: coin u with n  <->  coin 1 with n''
maxerr=0
for t in range(5):
    k=rng.uniform(-3,3,3); n=rng.normal(size=3); n/=np.linalg.norm(n)
    V1=tick(k,coin(n,u=U0)); n2=nmap(n); V2=tick(k,coin(n2,u=one))
    # T_h: right mult by h = u^-1 conj: V_{u,n} = T V_{1,n''} T^-1 with T psi = psi u
    T=np.kron(np.eye(2),np.array([Q(E4[i],U0) for i in range(4)]).T)
    maxerr=max(maxerr,abs(V1-T@V2@T.T).max())
print('frame equivalence max err',maxerr)
# closed form: (cos w - C)(sin w + n.g) = -S n.h, frame-1 (coin 1)
def gh(k):
    c=np.cos(k/2); s=np.sin(k/2)
    g=np.array([c[1]*c[2]*s[0], c[0]*c[2]*s[1], c[0]*c[1]*s[2]])
    h=np.array([c[0]*s[1]*s[2], -c[1]*s[0]*s[2], c[2]*s[0]*s[1]])
    return g,h
def resid(k,n):
    C,S=CS(k); g,h=gh(k); V=tick(k,coin(n,u=one)); ph=np.angle(np.linalg.eigvals(V))
    f=lambda w:(np.cos(w)-C)*(np.sin(w)+n@g)-S*(n@h)
    return max(np.minimum(abs(f(ph)),abs(f(-ph))))
mx=0
for t in range(200):
    k=rng.uniform(-6,6,3); n=rng.normal(size=3); n/=np.linalg.norm(n); mx=max(mx,resid(k,n))
print('closed form residual over 200 random (k,n):',mx)
# also check each of the 4 roots is hit: solve the quartic from the formula, compare sets
k=rng.uniform(-3,3,3); n=np.array([0.3,-0.5,0.8]); n/=np.linalg.norm(n)
C,S=CS(k); g,h=gh(k)
# trig polynomial -> polynomial in z=e^{iw}
# (cos w - C)(sin w + G) + S H = 0 ; cos=(z+1/z)/2, sin=(z-1/z)/(2i)
import numpy.polynomial.polynomial as P
G=n@g; H=n@h
# multiply by z^2: ((z^2+1)/2 - C z)((z^2-1)/(2i) + G z) + S H z^2
p1=np.array([0.5,-C,0.5]) # ascending powers: 1/2 - C z + 1/2 z^2
p2=np.array([-1/(2j),G,1/(2j)])
poly=P.polymul(p1,p2); poly=P.polyadd(poly,np.array([0,0,-S*H]))
roots=P.polyroots(poly); print('roots |z|',np.round(abs(roots),10),'phases',np.round(np.sort(np.angle(roots)),5))
print('numeric 8x8 phases',np.round(phases(tick(k,coin(n,u=one))),5))
