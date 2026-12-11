import numpy as np, json
exec(open('<local-path>').read().split('# unitarity')[0])
out={}
rng=np.random.default_rng(1)
# 1 exact law check: eigenphases phi of W_a: two at 2th (flat), pair with cos phi = cos2th - cos^2 th (3-G)/2 ; E=phi/2
errs=[];flat=[];errb=[];flatb=[]
for _ in range(200):
    k=rng.uniform(-np.pi,np.pi,3); t=rng.uniform(0,np.pi/2)
    G=np.cos(k[0])*np.cos(k[1])+np.cos(k[0])*np.cos(k[2])+np.cos(k[1])*np.cos(k[2])
    ev=np.linalg.eigvals(Wa(k,t)); 
    pred=np.cos(2*t)-np.cos(t)**2*(3-G)/2
    ph=np.angle(ev)
    # two eigenvalues = e^{2 i th}
    nflat=np.sort(np.abs(ev-np.exp(2j*t)))[:2].max(); flat.append(nflat)
    rest=sorted(ev,key=lambda z:abs(z-np.exp(2j*t)))[2:]
    errs.append(max(abs(np.cos(np.angle(z))-pred) for z in rest))
    evb=np.linalg.eigvals(Wb(k,t)); predb=1-np.cos(t)**2*(3-G)/2
    fb=np.sort(np.abs(evb-1))[:2].max(); flatb.append(fb)
    restb=sorted(evb,key=lambda z:abs(z-1))[2:]
    errb.append(max(abs(np.cos(np.angle(z))-predb) for z in restb))
out['a_law_err']=max(errs);out['a_flat_err']=max(flat);out['b_law_err']=max(errb);out['b_flat_err']=max(flatb)
# isotropy: depends only on G; G=3-k^2+O(k^4) check
# group velocity
def E_a(k,t):
    C2=(1+(np.cos(k[...,0])*np.cos(k[...,1])+np.cos(k[...,0])*np.cos(k[...,2])+np.cos(k[...,1])*np.cos(k[...,2])))/4
    return np.arccos(np.clip(np.cos(t)*np.sqrt(C2),-1,1))
def E_b(k,t):
    C2=(1+(np.cos(k[...,0])*np.cos(k[...,1])+np.cos(k[...,0])*np.cos(k[...,2])+np.cos(k[...,1])*np.cos(k[...,2])))/4
    return np.arcsin(np.cos(t)*np.sqrt(np.clip(1-C2,0,1)))
N=161
g=np.linspace(-np.pi,np.pi,N)
K=np.stack(np.meshgrid(g,g,g,indexing='ij'),-1)
h=g[1]-g[0]
vm={}
for t in [0.0,0.2,0.5,np.pi/4,1.0,1.3,1.5]:
    Ea=E_a(K,t); gr=np.stack(np.gradient(Ea,h,axis=(0,1,2)),-1); va=np.linalg.norm(gr,axis=-1)
    Eb=E_b(K,t); grb=np.stack(np.gradient(Eb,h,axis=(0,1,2)),-1); vb=np.linalg.norm(grb,axis=-1)
    # mask discontinuities at singular k (kink points) crudely by removing top 0.1%?  report max over interior
    vm[f'{t:.4f}']={'a_max':float(np.nanmax(va[2:-2,2:-2,2:-2])),'b_max':float(np.nanmax(vb[2:-2,2:-2,2:-2])),'b_over_cos':float(np.nanmax(vb[2:-2,2:-2,2:-2])/np.cos(t))}
out['vmax']=vm
# v_g vs c^2 k/E near bottom
t=0.5;k=np.array([0.05,0.02,-0.03]);e=1e-6
f=lambda kk:E_a(kk,t)
gradv=np.array([(f(k+e*np.eye(3)[i])-f(k-e*np.eye(3)[i]))/(2*e) for i in range(3)])
c2=t/np.tan(t)/4
out['vg_check']={'vg':gradv.tolist(),'c2k_over_E':(c2*k/f(k)).tolist()}
# masses table
th_list={}
for n in range(1,9): th_list[f'pi/2n n={n}']=np.pi/2/n
for m in [1,7,11,13]: th_list[f'2pi*{m}/30']=2*np.pi*m/30; th_list[f'pi*{m}/30']=np.pi*m/30
tab={}
for nm,t in th_list.items():
    c2=t/np.tan(t)/4 if abs(np.cos(t))>1e-12 else 0.0
    tab[nm]=dict(theta=t,m=t,c2=c2,c=float(np.sqrt(max(c2,0))),c_over_half=float(2*np.sqrt(max(c2,0))),M_inertial=float(4*np.tan(t)) if abs(np.cos(t))>1e-12 else None,b_speed=float(np.cos(t)/2),m2_over_theta1sq=None)
out['table']=tab
# E8 PF masses
A=2*np.eye(8)
edges=[(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(2,7)]  # E8 diagram: chain 7 + branch at node 3
for i,j in edges: A[i,j]=A[j,i]=-1
w,v=np.linalg.eigh(A); pf=np.abs(v[:,0]); pf=np.sort(pf/pf.min())
out['E8_PF_ratios']=pf.tolist()
zam=[1,2*np.cos(np.pi/5),2*np.cos(np.pi/30),4*np.cos(np.pi/5)*np.cos(7*np.pi/30),4*np.cos(np.pi/5)*np.cos(2*np.pi/15),4*np.cos(np.pi/5)*np.cos(np.pi/30),8*np.cos(np.pi/5)**2*np.cos(7*np.pi/30),8*np.cos(np.pi/5)**2*np.cos(2*np.pi/15)]
out['Zam']=zam
ph=[1,7,11,13,17,19,23,29]
out['phase_ratios_over_1']=[p/1 for p in ph]
th4=[2*np.pi*m/30 for m in (1,7,11,13)]
out['theta4_ratios']=[x/th4[0] for x in th4]
out['c2_ratios_E8']=[ (x/np.tan(x)/4) for x in th4]
out['mass_m_over_c2']=[4*np.tan(x) for x in th4]
out['4sin2_half']=[4*np.sin(x/2)**2 for x in th4]
out['2m2_ratio_to_theta1']= [ (x/th4[0])**2 for x in th4]
json.dump(out,open('<local-path>','w'),indent=1,default=float)
print({k:out[k] for k in ['a_law_err','a_flat_err','b_law_err','b_flat_err','vg_check']})
for k,v in vm.items(): print(k,v)
for k,v in tab.items(): print(k,{a:(round(b,4) if b is not None else None) for a,b in v.items()})
print('PF',np.round(pf,4)); print('Zam',np.round(zam,4)); print('th4 ratios',np.round(out['theta4_ratios'],3)); print('M=4tan',np.round(out['mass_m_over_c2'],3))
