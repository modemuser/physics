from packet import *
N=96;SIG=8.0
nh=np.array([.8,.5,.33]);nh/=np.linalg.norm(nh)
for m,f in ((0.3,0.1),(0.3,0.5)):
  s,_=solve_k0(nh,m,f)
  for mode in ('union','w only'):
    P=make_packet(N,SIG,s*nh,nh,m,[N/2]*3,+1)
    if mode=='w only':
        P['c']=P['c']*P['isw']
    v_pred,Eav,wfrac=predict(P)
    ts=np.array([0,20,40,60]);cs=[];ss=[]
    for t in ts:
        psi=to_real(kspace_state(P,t)); rho=(np.abs(psi)**2).sum(0); c,cv=moments(rho,N,nh); cs.append(c); ss.append(np.sqrt(np.trace(cv)/3))
    cs=np.unwrap(np.array(cs),axis=0,period=N)
    v=np.polyfit(ts,cs,1)[0]
    print(m,f,mode,'wfrac',round(wfrac,3),'|vpred|',np.linalg.norm(v_pred),'|vmeas|',np.linalg.norm(v),'cos',v@v_pred/np.linalg.norm(v)/np.linalg.norm(v_pred),'sig',ss[0],ss[-1], 'norm0',(np.abs(P['c'])**2).sum())
