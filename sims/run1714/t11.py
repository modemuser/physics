exec(open('t6.py').read().split("# (1) reversal-law")[0])
rng=np.random.default_rng(11); out={}
S_L=coin(None,u=U0); S_R=coinR(None)
ks=[rng.uniform(-3,3,3) for _ in range(6)]; I=np.eye(8)
M=np.vstack([np.kron(VR(k,S_R),I)-np.kron(I,tick(k,S_L)) for k in ks]); u,s,vh=np.linalg.svd(M); W=vh[-1].reshape(8,8); W=W/np.linalg.norm(W)*np.sqrt(8)
Uu,sv,Vh=np.linalg.svd(W); W=Uu@Vh
Z=np.zeros((8,8)); Y=np.block([[Z,-W.T],[W,Z]]); 
out['W orthogonal intertwiner V_R W = W V_L^T: err']=float(max(abs(VR(k,S_R)@W-W@tick(k,S_L).T).max() for k in ks))
out['Y^2+1']=float(abs(Y@Y+np.eye(16)).max())
U0m=lambda k: np.block([[tick(k,S_L),Z],[Z,VR(k,S_R)]])
k=ks[0]; out['Y U0 Y^-1 - U0^-1']=float(abs(Y@U0m(k)@Y.T-U0m(k).T).max()); out['[Y,U0]']=float(abs(Y@U0m(k)-U0m(k)@Y).max())
wL=np.r_[np.r_[U0,U0]/np.sqrt(2),np.zeros(8)]; wR=np.r_[np.zeros(8),np.r_[U0,U0]/np.sqrt(2)]
out['<w_R, Y w_L> (=+-1 means Y maps the L line onto the R line)']=float(wR@(Y@wL))
# pair tick with coin plane span{w_L, Y w_L} (the complex line of Y)
pl=np.c_[wL,Y@wL]; Q_,_=np.linalg.qr(pl); P=Q_@Q_.T; Sp=2*P-np.eye(16)
Rev16=np.kron(np.eye(2),Rv)
def Dpair(k):
    D=np.zeros((16,16)); D[:8,:8]=blockD(k); D[8:,8:]=np.block([[A_gen(k,True),np.zeros((4,4))],[np.zeros((4,4)),A_gen(-k,True).T]]); return D
def Upair(k): return Rev16@Dpair(np.asarray(k,float))@Sp
Uk=Upair(k); out['pair tick orth']=float(abs(Uk@Uk.T-np.eye(16)).max())
out['[Y,pair tick]']=float(abs(Y@Uk-Uk@Y).max()); out['Y Upair Y^-1 - Upair^-1']=float(abs(Y@Uk@Y.T-Uk.T).max())
# commutant of pair tick
Mm=np.vstack([np.kron(np.eye(16),Upair(kk).T)-np.kron(Upair(kk),np.eye(16)) for kk in ks]); s=np.linalg.svd(Mm,compute_uv=False)
out['pair-plane tick real commutant dim']=int((s<1e-9*s[0]).sum())
out['pair-plane tick phases']=np.round(np.sort(np.angle(np.linalg.eigvals(Uk))),4).tolist()
json.dump(out,open('t11_results.json','w'),indent=1,default=float)
for a,b in out.items(): print(a,':',b)
