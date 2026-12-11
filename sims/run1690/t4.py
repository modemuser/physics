from lib90 import *
J,info=sector_J(Vst)
names=['zero','pi','wp','wm','tp','tm','qp','qm']
key1={'zero':(0,0,0),'pi':(1,0,0),'wp':(0,1,0),'wm':(0,-1,0),'tp':(0,0,1),'tm':(0,0,-1),'qp':(1,0,-1),'qm':(-1,0,1)}
Jt=[np.kron(J[a],np.eye(8))+np.kron(np.eye(8),J[a]) for a in range(3)]
J2f=sum(x@x for x in Jt)
def ck(l1,l2):
    a=key1[l1];b=key1[l2]; return ((a[0]+b[0])%2,a[1]+b[1],a[2]+b[2])
def run(n,K,labels,mode):
    n=u_unit(n); k=K*n/2; b=bands(k)
    vec={l:b[l][0]/np.linalg.norm(b[l][0]) for l in names}
    Jn=sum(n[a]*Jt[a] for a in range(3))
    groups={}
    L=labels
    for ia,l1 in enumerate(L):
        for ib,l2 in enumerate(L):
            if mode=='sym' and ib<ia: continue
            if mode=='alt' and ib<=ia: continue
            if mode=='both' : pass
            key=ck(l1,l2); m=key[1]+key[2]
            if mode=='sym':
                v=np.kron(vec[l1],vec[l2]) if ia==ib else (np.kron(vec[l1],vec[l2])+np.kron(vec[l2],vec[l1]))/np.sqrt(2)
            elif mode=='alt':
                v=(np.kron(vec[l1],vec[l2])-np.kron(vec[l2],vec[l1]))/np.sqrt(2)
            else: v=np.kron(vec[l1],vec[l2])
            groups.setdefault((key[0],m),[]).append(((l1,l2),v))
    rows=[]
    for (p,m),lst in sorted(groups.items(),key=lambda t:(-t[0][1],t[0][0])):
        B=np.array([v for _,v in lst]).T
        Q,Rr=np.linalg.qr(B); rk=np.sum(np.abs(np.diag(Rr))>1e-9); 
        # use SVD for rank
        u,s,vh=np.linalg.svd(B,full_matrices=False); Q=u[:,s>1e-9]
        M=Q.conj().T@Jn@Q; M=(M+M.conj().T)/2; wv,vv=np.linalg.eigh(M)
        st=Q@vv; j2=[float((st[:,i].conj()@J2f@st[:,i]).real) for i in range(len(wv))]
        rows.append(dict(pi=p,m_in_K_over_4=m,mult=int(Q.shape[1]),Jn=[round(float(x),2) for x in wv],J2=[round(x,2) for x in j2]))
    return rows
out={}
sets={'all8':names,'triplet':['pi','qp','qm']}
for sn,L in sets.items():
    for mode in ['both','sym','alt']:
        for dn,n,K in [('z',[0,0,1],0.05),('111',[1,1,1],0.1)]:
            r=run(n,K,L,mode); out['%s_%s_%s'%(sn,mode,dn)]=r
            tot=sum(x['mult'] for x in r)
            print(sn,mode,dn,'dim',tot)
            for x in r:
                if abs(x['m_in_K_over_4'])>=1: print('   pi=%d  phase~%+d K/4 : mult %d  Jn %s  J2 %s'%(x['pi'],x['m_in_K_over_4'],x['mult'],x['Jn'],x['J2']))
            fr=[x for x in r if x['m_in_K_over_4']==0]
            print('   (frozen/almost frozen, m=0):',[(x['pi'],x['mult']) for x in fr])
json.dump(out,open('res4.json','w'),indent=1,default=float)
