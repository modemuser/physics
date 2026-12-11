# run 1699 task B2a: tensor (T_d, helicity) content of the six pair counts built from the link amplitudes of a SCALAR plane wave:
# first order  P_ij = g_i + g_j (cross term with the uniform background) and second order P_ij = g_i conj(g_j), g_i = exp(i k.s_i).
import numpy as np, json, itertools
s=np.array([(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)],float)/2
pairs=[(i,j) for i in range(4) for j in range(i+1,4)]
# dictionary (gauge B): P_ij = s_i^a s_j^b h_ab  (i != j), h symmetric 6 unknowns
sym=[(0,0),(1,1),(2,2),(0,1),(1,2),(0,2)]
A=np.zeros((6,6))
for r,(i,j) in enumerate(pairs):
    for c,(a,b) in enumerate(sym):
        A[r,c]=s[i,a]*s[j,b] if a==b else s[i,a]*s[j,b]+s[i,b]*s[j,a]
print('det of dictionary',np.linalg.det(A))
def h_of(P):
    v=np.linalg.solve(A,P); h=np.zeros((3,3),complex)
    for c,(a,b) in enumerate(sym): h[a,b]=h[b,a]=v[c]
    return h
def tt_fraction(h,k):
    n=k/np.linalg.norm(k); Pt=np.eye(3)-np.outer(n,n)
    hT=Pt@h@Pt; tr=np.trace(hT)/2; hTT=hT-tr*Pt
    nrm=lambda x:np.vdot(x,x).real
    return dict(tt=nrm(hTT)/nrm(h),trace=nrm(tr*Pt)/nrm(h),long=nrm(np.outer(n,n)*(n@h@n))/nrm(h))
# T_d irreps of the 6 pair numbers: A1 (trace), E, T2 via the h components: A1: tr h; E: (hxx-hyy, hxx+hyy-2hzz); T2: (hyz,hzx,hxy)
def irreps(h):
    a1=np.trace(h)/np.sqrt(3); e=np.array([h[0,0]-h[1,1],(h[0,0]+h[1,1]-2*h[2,2])/np.sqrt(3)])/np.sqrt(2); t2=np.array([h[1,2],h[0,2],h[0,1]])*np.sqrt(2)
    n=lambda x:float(np.vdot(x,x).real)
    tot=n(a1)+n(e)+n(t2)
    return dict(A1=n(a1)/tot,E=n(e)/tot,T2=n(t2)/tot)
out={}
rows=[]
for name,d in [('z',(0,0,1)),('110',(1,1,0)),('111',(1,1,1)),('123',(1,2,3))]:
    d=np.array(d,float);d/=np.linalg.norm(d)
    for kmag in [0.05,0.1,0.2,0.4,0.8]:
        k=kmag*d; g=np.exp(1j*(s@k))
        P1=np.array([g[i]+g[j] for i,j in pairs]); P2=np.array([(g[i]*np.conj(g[j])) for i,j in pairs])
        # remove the uniform part (k=0 value) so only the variation is measured
        P1v=P1-np.array([2.0]*6); P2v=P2.real-1.0
        h1=h_of(P1v); h2=h_of(P2v.astype(complex))
        rows.append(dict(dir=name,k=kmag,order1_tt=tt_fraction(h1,k)['tt'],order1_irr=irreps(h1),order1_long=tt_fraction(h1,k)['long'],
                         order2_tt=tt_fraction(h2,k)['tt'],order2_irr=irreps(h2),order2_long=tt_fraction(h2,k)['long']))
out['rows']=rows
for r in rows: print(r['dir'],r['k'],'o1 TT %.3e'%r['order1_tt'],{a:round(b,3) for a,b in r['order1_irr'].items()},'| o2 TT %.3e'%r['order2_tt'],{a:round(b,3) for a,b in r['order2_irr'].items()})
# exponents of TT fraction vs k
for name in ['z','110','111','123']:
    ks=np.array([r['k'] for r in rows if r['dir']==name]);
    for o in ['order1_tt','order2_tt']:
        v=np.array([r[o] for r in rows if r['dir']==name]);
        sl=np.polyfit(np.log(ks[:4]),np.log(v[:4]+1e-300),1)[0]
        out['exp_%s_%s'%(o,name)]=float(sl)
        print('exponent of TT fraction vs k',name,o,round(sl,3))
# image of the map link amplitudes -> pair sums: rank and irreps
M=np.zeros((6,4))
for r,(i,j) in enumerate(pairs): M[r,i]=M[r,j]=1
print('rank of pair sum map',np.linalg.matrix_rank(M))
# project the image onto E: E basis in P space
Hbasis=[]
for c,(a,b) in enumerate(sym):
    v=np.zeros(6);v[c]=1;Hbasis.append(A@v)
# E directions in h: (xx-yy),(xx+yy-2zz): in P-space
Ev=[A@np.array([1,-1,0,0,0,0.]),A@np.array([1,1,-2,0,0,0.])]
Q,_=np.linalg.qr(np.array(Ev).T)
img=np.linalg.qr(M)[0]
print('overlap of the image of single-link sums with E (norm of projection of image onto E):',np.linalg.norm(Q.T@img))
json.dump(out,open('<local-path>','w'),indent=1,default=float)
