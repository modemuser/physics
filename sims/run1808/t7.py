from common import *
m=0.3
def comm(Q,fn=lambda x:W16(x,m),n=16):
    N,s=nullsp_fast([(fn(x),fn(x)) for x in Q],n); return N
t=np.linspace(0.17,1.1,6)
ax=[np.array([[a,0,0] for a in t]),np.array([[0,a,0] for a in t]),np.array([[0,0,a] for a in t])]
print('xyz axes union',len(comm(np.vstack(ax))), ' x&z',len(comm(np.vstack([ax[0],ax[2]]))),' x&y',len(comm(np.vstack([ax[0],ax[1]]))))
print('axes+rest',len(comm(np.vstack(ax+[np.zeros((1,3))]))))
# splitting of w and theta
def split(q):
    return om_w(q,m)-om_t(q,m)
for d in [(1,0,0),(1,1,0),(1,1,1),(1,2,3),(0,1,2)]:
    d=np.array(d,float); d/=np.linalg.norm(d)
    print(d.round(3),[ (split(a*d)/a**4/ (sum(d[i]**2*d[j]**2 for i in range(3) for j in range(i+1,3)) or 1)) for a in [0.05,0.1,0.2]])
