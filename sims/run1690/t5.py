from lib90 import *
out={}
oms=lambda k: float(np.arccos(np.prod(np.cos(np.asarray(k)/2))))
th=lambda k: float(0.5*np.arccos(np.prod(np.cos(np.asarray(k)))))
def vg(f,K,n,h=1e-5): return (f((K+h)*n)-f((K-h)*n))/(2*h)
rows=[]
for nm,n in [('111',[1,1,1]),('123',[1,2,3]),('110',[1,1,0]),('z',[0,0,1])]:
    n=u_unit(n); S=float(n[0]**2*n[1]**2+n[0]**2*n[2]**2+n[1]**2*n[2]**2)
    for K in [0.05,0.2,0.5,1.0,2.0]:
        vo=vg(oms,K,n); vt=vg(th,K,n); vt_half=vg(th,K/2,n)
        rows.append(dict(dir=nm,S=S,K=K,vg_oms_over_c=2*vo,vg_theta_over_c=2*vt,id_vg_oms_K_eq_vg_theta_Khalf=float(abs(vo-vt_half)),
            dev_oms_over_Sk2=(2*vo-1)/(S*K**2) if S>0 else None, dev_theta_over_Sk2=(2*vt-1)/(S*K**2) if S>0 else None,
            ratio_pair_to_tensor_phase=float((2*th(K*n/2))/oms(K*n))))
for r in rows: print(r['dir'],r['K'],'v_oms/c-1=%.3e v_theta/c-1=%.3e'%(r['vg_oms_over_c']-1,r['vg_theta_over_c']-1),'/(S K^2): %s %s'%(r['dev_oms_over_Sk2'],r['dev_theta_over_Sk2']),'identity vg_oms(K)-vg_th(K/2)=%.1e'%r['id_vg_oms_K_eq_vg_theta_Khalf'],'phase ratio 2th(K/2)/oms(K)=%.15f'%r['ratio_pair_to_tensor_phase'])
out['group_speed_rows']=rows
# physical numbers
hbarc_eVm=1.973269804e-7
def ka(E_eV,a): return E_eV*a/hbarc_eVm
nums=[]
for label,E in [('1 MeV photon',1e6),('100 keV photon',1e5),('2 eV optical',2.0)]:
    for a in [1e-21,1e-18,1e-15]:
        k=ka(E,a); S=1/3
        nums.append(dict(light=label,a_m=a,ka=k,pair_light_vs_longwave_GW=S*k**2/8,triplet_light_vs_longwave_GW=S*k**2/2,triplet_light_vs_tensor_band_same_K=3*S*k**2/8,pair_light_vs_tensor_same_K=0.0))
# GW
for f in [100.0]:
    k=2*np.pi*f/2.99792458e8
    for a in [1e-21,1e-15]:
        nums.append(dict(light='GW %g Hz'%f,a_m=a,ka=k*a,tensor_speed_deficit=(1/3)*(k*a)**2/8))
# bound: a_max for fractional speed difference < 1e-15, S=1/3
amax=[]
for label,E in [('1 MeV',1e6),('100 keV',1e5),('2 eV',2.0)]:
    for nm,coef in [('pair-light vs long-wave GW',1/8),('triplet-light vs long-wave GW',1/2)]:
        kmax=np.sqrt(1e-15/((1/3)*coef)); amax.append(dict(E=label,case=nm,a_max_m=float(kmax*hbarc_eVm/E)))
out['numbers']=nums; out['a_max_for_1e-15']=amax
for x in nums: print(x)
for x in amax: print(x)
# arrival time over 1 Gpc for a=1e-21
D=3.0857e25; t=D/2.99792458e8
for x in nums[:3]:
    print(x['light'],'a=%g'%x['a_m'],'dt over 1 Gpc: pair %.3e s, triplet %.3e s'%(x['pair_light_vs_longwave_GW']*t,x['triplet_light_vs_longwave_GW']*t))
json.dump(out,open('res5.json','w'),indent=1,default=float)
