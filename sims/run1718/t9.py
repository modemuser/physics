from lib18 import *
from lib8 import Vstar
rng=np.random.default_rng(9)
inv=np.linalg.inv
def pk(k): return perm_k(k)
Z=np.zeros((4,4))
def blk(a,b): return np.block([[a,Z],[Z,b]])
best={}
for _ in range(1):
  pass
cands={}
def mk(k):
    kp=pk(k); out={}
    for ax in range(3):
        F=Fa(ax,kp[ax])
        for nm,Th in (('diag(F,F)',blk(F,F)),('diag(F,F^-1)',blk(F,inv(F))),('diag(F^-1,F)',blk(inv(F),F)),('diag(F^-1,F^-1)',blk(inv(F),inv(F)))):
            for rv in (0,1):
                R=Rv if rv else np.eye(8)
                out['axis %s %s %s'%('xyz'[ax],nm,'Rev' if rv else '')]=(inv(Th)@Phi, R@inv(Th)@Phi)
    return out
res={}
for _ in range(5):
    k=rng.uniform(-1,1,3); kp=pk(k); T=Vstar(k); Tp=Vstar(kp)
    for key,(Pa,Pb) in mk(k).items():
        for tag,P in (('',Pa),('Rev+',Pb)):
            e=abs(P@T@inv(P)-Tp).max(); res.setdefault(tag+key,[]).append(e)
b=sorted((max(v),k) for k,v in res.items())[:4]
print('V*: best natural candidate P=Theta^-1 Phi (max dev over 5 k):',b)
# also the IIa-like structure on V*: does Phi commute with the coin S8 and Rev
print('Phi commutes with S8',abs(Phi@S8-S8@Phi).max(),' with Rev',abs(Phi@Rv-Rv@Phi).max())
# P-hat lead: P e^{i mu X} on the pair at rest and on axis
exec(open('t6.py').read().split("print('X^2=1'")[0].split("from scipy.linalg import expm")[0].replace("exec(open('t3.py')","exec(open('t3.py')"))
