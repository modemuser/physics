from lib88 import *
import itertools
res={}
# ---- E12 net pair tick: Unet(K/2) x Unet(K/2) on 64
def classes_net(n,K):
    n=np.asarray(n,float); n/=np.linalg.norm(n); q=K*n/2
    ev,V=np.linalg.eig(Unet(q)); ph=np.angle(ev)
    w=omnet(q)
    lab=[]
    for p in ph:
        if abs(np.exp(1j*p)-np.exp(1j*w))<1e-8: lab.append('+w')
        elif abs(np.exp(1j*p)-np.exp(-1j*w))<1e-8: lab.append('-w')
        elif abs(np.exp(1j*p)-1)<1e-8: lab.append('0')
        elif abs(np.exp(1j*p)+1)<1e-8: lab.append('pi')
        else: lab.append('?')
    return ph,lab,w
ph,lab,w=classes_net([1,2,3],0.2)
res['net_labels_counts']={l:lab.count(l) for l in set(lab)}
print('net single tick label counts',res['net_labels_counts'])
# sums: moving pair (+w,+w): 2w(K/2); mixed; check speeds
tab=collections=None
import collections
cnt=collections.Counter()
for a in lab:
    for b in lab: cnt[(a,b)]+=1
sums=collections.Counter()
def key(a,b):
    s={'+w':(0,1),'-w':(0,-1),'0':(0,0),'pi':(1,0)}
    x=s[a];y=s[b]; return ((x[0]+y[0])%2,x[1]+y[1])
for (a,b),c in cnt.items(): sums[key(a,b)]+=c
res['net_pair_classes']={str(k):v for k,v in sums.items()}
print('net pair classes (pi-mult, n*w_s(K/2)): mult',dict(sums))
# speed coefficient: n*w_s(K/2) = n|K|/4 : n=2 -> c|K|
# link-pair (literal corner links) content of the moving pair state and moving x frozen states, T_d-ish: vector/tensor moments
dcorn=np.array([t for t in order],float)/2   # 8 corner directions in basis order of D
def moments(Psi):
    # Psi 8x8 pair amplitude (i,j); h_ab = sum Psi_ij d_i^a d_j^b ; scalar = sum Psi_ij (d_i.d_j)? use h
    h=dcorn.T@Psi@dcorn
    hs=(h+h.T)/2; tr=np.trace(hs); t=hs-tr/3*np.eye(3)
    E=(abs((t[0,0]-t[1,1])/np.sqrt(2))**2+abs((2*t[2,2]-t[0,0]-t[1,1])/np.sqrt(6))**2); T2=2*(abs(t[0,1])**2+abs(t[0,2])**2+abs(t[1,2])**2)
    return dict(trace2=float(abs(tr)**2/3),E=float(E),T2=float(T2),antisym=float(np.linalg.norm((h-h.T)/2)**2),norm=float(np.linalg.norm(h)**2))
rows=[]
for K in [0.02,0.05,0.1,0.2,0.4]:
    n=np.array([1,2,3.])/np.sqrt(14); q=K*n/2
    ev,V=np.linalg.eig(Unet(q)); 
    w=omnet(q); mov=[i for i in range(8) if abs(np.exp(1j*np.angle(ev[i]))-np.exp(1j*w))<1e-8][0]
    v=V[:,mov]/np.linalg.norm(V[:,mov]); Psi=np.outer(v,v)
    m=moments(Psi); m['K']=K; m['dim']='mov x mov'; rows.append(m)
    # moving x frozen: tensor sym  
res['net_mov_x_mov_moments']=rows
for m in rows: print({k:(round(x,6) if isinstance(x,float) else x) for k,x in m.items()})
# ---- J content of net moving pair: scalar (no spin) -> helicity 0 only: vector moment along K
json.dump(res,open('res6.json','w'),indent=1,default=float)
