from packet import *
N=96;SIG=8.0
nh=np.array([.8,.5,.33]);nh/=np.linalg.norm(nh)
for m,f in ((0.3,0.1),(0.3,0.5),(0.1,0.1)):
  s,_=solve_k0(nh,m,f)
  P=make_packet(N,SIG,s*nh,nh,m,[N/2]*3,+1); K=kmoment_setup(P)
  v_pred,Eav,wf=predict(P)
  ts=np.linspace(0,320 if f<.2 else 64,9)
  out=[kmoments(P,K,t) for t in ts]
  cs=np.array([o[0] for o in out]); v=np.polyfit(ts,cs,1)[0]
  c0,cv0,n0=out[0]
  print(m,f,'|vpred|',np.linalg.norm(v_pred),'|vk|',np.linalg.norm(v),'cos',v@v_pred/np.linalg.norm(v)/np.linalg.norm(v_pred),'sig0',np.sqrt(np.trace(cv0)/3),'sigT',np.sqrt(np.trace(out[-1][1])/3))
  if f>.4:
    psi=to_real(kspace_state(P,32)); rho=(np.abs(psi)**2).sum(0); c,cv=moments(rho,N,nh); print('  real-space t=32',c, 'k-space',kmoments(P,K,32)[0])
