from lib88 import *
J,info=sector_J(Vst)
names=['zero','pi','wp','wm','tp','tm','qp','qm']
key1={'zero':(0,0,0),'pi':(1,0,0),'wp':(0,1,0),'wm':(0,-1,0),'tp':(0,0,1),'tm':(0,0,-1),'qp':(1,0,-1),'qm':(-1,0,1)}  # (pi-mult, n_omega, n_theta)
def ck(l1,l2):
    a=key1[l1];b=key1[l2]; return ((a[0]+b[0])%2,a[1]+b[1],a[2]+b[2])
def cname(k):
    m,nw,nt=k; s=[]
    if m: s.append('pi')
    if nw: s.append('%+d*w_s'%nw)
    if nt: s.append('%+d*th'%nt)
    return ' '.join(s) if s else '0'
def table(n,K):
    n=np.asarray(n,float); n/=np.linalg.norm(n); k=K*n/2
    b=bands(k)
    vec={l:b[l][0]/np.linalg.norm(b[l][0]) for l in names}
    Jn=sum(n[a]*(np.kron(J[a],np.eye(8))+np.kron(np.eye(8),J[a])) for a in range(3))
    Jt=[(np.kron(J[a],np.eye(8))+np.kron(np.eye(8),J[a])) for a in range(3)]
    J2=sum(x@x for x in Jt)
    groups={}
    for l1 in names:
        for l2 in names: groups.setdefault(ck(l1,l2),[]).append((l1,l2))
    rows=[]
    th=float(theta(k)); w=float(omnet(k))
    for key,lst in groups.items():
        B=np.array([np.kron(vec[a],vec[c]) for a,c in lst]).T
        Q,_=np.linalg.qr(B)
        M=Q.conj().T@Jn@Q; M=(M+M.conj().T)/2
        wv,v=np.linalg.eigh(M)
        Js=[(round(float(wv[j]),2),round(float((Q@v[:,j]).conj()@J2@(Q@v[:,j])).real,2)) for j in range(len(wv))]
        phase=key[0]*np.pi+key[1]*w+key[2]*th
        rows.append(dict(key=cname(key),mult=len(lst),speed_over_K=float(((phase+np.pi/2)%np.pi-np.pi/2)/K) ,JnJ2=Js))
    return rows
out={}
for name,n in [('z',[0,0,1]),('111',[1,1,1]),('123',[1,2,3])]:
    K=0.2 if name!='z' else 0.05
    r=table(n,K); out[name]=r
    print(name,'K',K)
    for t in sorted(r,key=lambda t:-t['speed_over_K']): print(t['mult'],t['key'],round(t['speed_over_K'],4),t['JnJ2'])
json.dump(out,open('res4.json','w'),indent=1)
