import json,time,sys,base64
from packet import *
N=96; SIG=8.0
dirs={'axis':np.array([1.,0,0]),'diag':np.ones(3)/np.sqrt(3),'generic':np.array([.8,.5,.33])/np.linalg.norm([.8,.5,.33])}
HTMLCASES=[('generic',0.3,0.1),('generic',0.3,0.5),('generic',0.3,0.9)]
PNGCASES=[('diag',0.3,0.1),('diag',0.3,0.9)]
NFR_TABLE=9; NFR_HTML=60
results=[]; htmldata={}; slices={}
t_start=time.time()
for dname,nh in dirs.items():
  clim=massless_limit(nh)
  for m in (0.1,0.3):
    for f in (0.1,0.5,0.9):
      f_nom=f; s,vmax=solve_k0(nh,m,f)
      if s is None:
          f=round(0.9*vmax,3); s,_=solve_k0(nh,m,f)   # nominal 0.9 not reachable: lattice limit of the massive band lower
      T=int(round(4*SIG/f)) if f>0.2 else 120; 
      D=4*SIG   # nominal displacement
      x0=np.array([N/2,N/2,N/2])-0.5*D*nh
      P=make_packet(N,SIG,s*nh,nh,m,x0,+1)
      q0=P['q0']; nh_=q0/np.linalg.norm(q0)
      v_pred,Eav,wfrac=predict(P)
      om0=float(om_w(q0,m)); vg0=grad(lambda x:om_w(x,m),q0)
      nfr=NFR_HTML if (dname,m,f_nom) in HTMLCASES or (dname,m,f_nom) in PNGCASES else NFR_TABLE
      times=np.round(np.linspace(0,T,nfr)).astype(int)
      K=kmoment_setup(P); cens=[];covs=[];fL=[];norms=[];projs=[];sl=[];rcens=[];rsig=[]
      for t in times:
          C=kspace_state(P,t); fL.append(float((np.abs(C[:8])**2).sum()/(np.abs(C)**2).sum()))
          psi=to_real(C); rho=(np.abs(psi)**2).sum(0); norms.append(float(rho.sum()))
          cen_r,cov_r=moments(rho,N,nh_); rcens.append(cen_r); rsig.append(float(np.sqrt(np.trace(cov_r)/3)))
          cen,cov,_=kmoments(P,K,t); cens.append(cen); covs.append(cov)
          if (dname,m,f_nom) in HTMLCASES or (dname,m,f_nom) in PNGCASES:
              projs.append(rho.sum(2).astype(np.float32)); zc=int(round(cen[2]))%N; sl.append(rho[:,:,zc].astype(np.float32))
      cens=np.array(cens); covs=np.array(covs)
      # unwrap
      rc=np.array(rcens); realdev=float(np.max(np.abs(((rc-cens+N/2)%N)-N/2)))
      tt=times.astype(float)
      vfit=np.array([np.polyfit(tt,cens[:,a],1)[0] for a in range(3)])
      sp=lambda cv: (float(nh_@cv@nh_), float(np.sqrt(max((np.trace(cv)-nh_@cv@nh_)/2,0))))
      s_par0,s_perp0=sp(covs[0]); s_par1,s_perp1=sp(covs[-1])
      # chirality / hand at k0 for both helicities (single momentum) and packet
      hand={}
      for hl in (+1,-1):
          v,hv=P['refs'][hl]
          Z=float((v.conj()@Zc@v).real); hand[f'h{hl:+d}']=dict(helicity_value=hv,Z_k0=Z,fL_k0=(1+Z)/2)
      beta=float(np.linalg.norm(v_pred))
      phi0=float(phi_w(q0)); 
      res=dict(dir=dname,m=m,f_target=f,f_nominal=f_nom,k0_q=q0.tolist(),k0_mag_q=float(np.linalg.norm(q0)),nticks=int(T),N=N,sigma_grid=SIG,
          omega_shell=om0,E_cont_sqrt_m2_plus_q2=float(np.sqrt(m**2+q0@q0)),E_cont_sqrt_m2_plus_phi2=float(np.sqrt(m**2+phi0**2)),
          vg_k0_grid_per_tick=float(np.linalg.norm(vg0)),v_cont_p_over_E=float(np.linalg.norm(q0)/np.sqrt(m**2+q0@q0)),
          massless_limit_speed_dir=float(clim),massive_vmax_w=float(vmax),
          v_pred_avg=v_pred.tolist(),speed_pred_avg=beta,v_meas_fit=vfit.tolist(),speed_meas=float(np.linalg.norm(vfit)),
          rel_dev_speed=float((np.linalg.norm(vfit)-beta)/beta),vec_dev=float(np.linalg.norm(vfit-v_pred)/beta),
          E_avg_packet=float(Eav),w_type_weight=float(wfrac),sub=P['sub'],hval=P['hval'],band_count_hist=P['nbands_counts'],
          norm_rel_min=float(min(norms)/norms[0]),norm_rel_max=float(max(norms)/norms[0]),
          sigpar_t0=s_par0**.5,sigpar_T=s_par1**.5,sigperp_t0=s_perp0,sigperp_T=s_perp1,
          realspace_vs_kspace_com_maxdev=realdev,realspace_sigma_final=rsig[-1],
          displacement_widths=float(np.linalg.norm(vfit)*T/SIG),
          fL_packet_mean=float(np.mean(fL)),fL_packet_min=float(min(fL)),fL_packet_max=float(max(fL)),fL_t0=fL[0],
          hand=hand,sin_phi_over_sin_omega=float(np.sin(phi0)/np.sin(om0)),
          Z_packet_t0=2*fL[0]-1)
      results.append(res)
      print(dname,m,f,'T',T,'k0',round(res['k0_mag_q'],4),'v_pred',round(beta,5),'v_meas',round(res['speed_meas'],5),'dev',f"{res['rel_dev_speed']:.2e}",'sig',round(res['sigpar_t0'],2),'->',round(res['sigpar_T'],2),'fL',round(fL[0],4),'beta-hands',hand['h+1']['Z_k0'],f'{time.time()-t_start:.0f}s',flush=True)
      if projs:
          key=f'{dname}_m{m}_f{f_nom}'
          htmldata[key]=dict(proj=np.array(projs),slice=np.array(sl),times=times.tolist(),cen=cens.tolist())
json.dump(results,open('results_cases.json','w'),indent=1)
np.savez_compressed('frames.npz',**{k+'_proj':v['proj'] for k,v in htmldata.items()},**{k+'_slice':v['slice'] for k,v in htmldata.items()},**{k+'_times':np.array(v['times']) for k,v in htmldata.items()})
