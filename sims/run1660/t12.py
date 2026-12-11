import sys, json; sys.path.insert(0,'<local-path>')
from lib60 import *
from t9 import matrix
def wall(m0,Nc=60,width=0.0):
    N=2*Nc; x=np.arange(N)/2.0   # cubes
    # two walls at x=Nc/2 and 3Nc/2 (cubes)? ring length Nc cubes: walls at Nc/4 and 3Nc/4
    L_=Nc; x1=L_/4; x2=3*L_/4
    if width==0:
        mx=np.where((x>=x1)&(x<x2),-m0,m0)
    else:
        mx=m0*np.tanh((x-x1)/width)*np.tanh((x2-x)/width)*(-1)
        mx=-mx   # +m0 outside? sign convention: negative inside
        mx=np.where(np.abs(mx)>0,mx,0)
        mx=-m0*np.tanh((x-x1)/width)*np.tanh((x2-x)/width)   # -m0 inside, +m0 outside after sign
        mx=-mx if False else mx
    return mx,x1,x2
res={}
for m0,width in ((0.15,0.0),(0.15,6.0),(0.3,0.0)):
    mx,x1,x2=wall(m0,60,width)
    M=matrix(mx); ev,vec=np.linalg.eig(M); E=-np.angle(ev); N=len(mx); x=np.arange(N)/2.0
    near=[i for i in range(len(E)) if abs(E[i])<0.03]
    print('m0',m0,'width',width,'count |E|<0.03:',len(near),' E:',np.round(sorted(E[near]),5)[:30],flush=True)
    # localisation of these states: weight profile around the wall x1, fold
    w=(abs(vec.reshape(16,N,-1))**2).sum(0)
    for i in near[:6]:
        p=w[:,i]; cm=np.sum(p*x)
        dist=np.minimum(abs(x-x1),abs(x-x2)); rms=np.sqrt(np.sum(p*dist**2))
        print('   E=%.5f  rms dist from nearest wall %.3f cubes; weight within 1 cube of a wall %.3f'%(E[i],rms,p[dist<1].sum()))
    res[f'{m0}_{width}']=dict(E=sorted(float(e) for e in E[near]),kappa_pred=2*m0)
json.dump(res,open('t12.json','w'))
