import sys, json, numpy as np
sys.path.insert(0,'<local-path>')
from run import *
res = {}
Mt = 5e-4; b0 = 40.
# (1) light, four rules, M/b = 1.25e-5 (linear regime), cube axis, k0 = 0.05; and b = 20, 80
res['light_axis_k0.05'] = {}
for rule in ['R1light','R2light','R3light','GRlight']:
    rows=[]
    for b in (20.,40.,80.):
        M=Mt*b/b0
        a,dt,v0 = light_case(rule,M,b,0.05)
        S = Lshap(300*b,300*b,b)
        rows.append(dict(b=b, M=M, alpha=a, K_alpha_b_over_2M=a*b/(2*M), shapiro_over_2ML=dt/(2*M*S)))
    res['light_axis_k0.05'][rule]=rows
    print(rule,[(r['b'],round(r['K_alpha_b_over_2M'],5),round(r['shapiro_over_2ML'],5)) for r in rows],flush=True)
# (2) finite M/b: second order (GR check: K = 2 (1 + 15 pi/16 M/b ...) ; exact isotropic Schwarzschild null speed)
res['K_vs_M_over_b']={}
for rule in ['R2light','R3light','GRlight']:
    vals=[]
    for M in (2.0,1.0,0.4,0.2,0.1,0.05,0.005):
        a,dt,v0=light_case(rule,M,40.,0.05); vals.append((M/40.,a*40./(2*M)))
    res['K_vs_M_over_b'][rule]=vals; print(rule,[(round(x,5),round(y,5)) for x,y in vals],flush=True)
# (3) lattice effects: direction and k0
res['lattice_K']={}
for rule in ['R2light','R3light']:
    for d in [(1,0,0),(1,1,0),(1,1,1)]:
        for k0 in (0.05,0.2,0.5,1.0):
            a,dt,v0=light_case(rule,Mt,40.,k0,direction=d)
            res['lattice_K'][f'{rule}_{d}_{k0}']=dict(K=a*40/(2*Mt),shapiro=dt/(2*Mt*Lshap(12000,12000,40.)),speed_over_c=float(np.linalg.norm(v0)/C0))
            print(rule,d,k0,'K',round(a*40/(2*Mt),5),'Shapiro',round(dt/(2*Mt*Lshap(12000,12000,40.)),5),'speed/c',round(np.linalg.norm(v0)/C0,5),flush=True)
# (4) bodies, continuum
res['body_ratio']={}
for rule in ['R1body','R2body','R3body']:
    rows=[]
    for v in (0.05,0.1,0.3,0.5,0.7,0.9,0.99):
        m=0.1
        k = m*v/(C0*np.sqrt(1-v*v))
        b=40.; M=5e-4*b*v*v          # alpha_N = 1e-3
        H = make_H(rule,M,nu=m,cont=True); X=300*b
        x0=np.array([-X,b,0.]); k0=np.array([k,0,0.])
        a,t,y,v0 = trace(H,x0,k0,X)
        vv = v0[0]/C0; alN = 2*M/(b*vv**2)
        rows.append(dict(v=float(vv),alpha=a,ratio_to_Newton=a/alN, pred={'R1body':1-vv**2,'R2body':1.0,'R3body':1+vv**2}[rule]))
    res['body_ratio'][rule]=rows
    print(rule,[(round(r['v'],3),round(r['ratio_to_Newton'],4),round(r['pred'],4)) for r in rows],flush=True)
# (5) body on the lattice, R1 (run 1643 law: cos E = cos th sqrt((1+G)/4), th = nu N)
res['body_lattice_R1']={}
for nu in (0.1,0.3,0.5):
    rows=[]
    for kk in (0.05,0.2,0.5):
        b=40.;X=300*b
        k0=np.array([kk,0,0.]); x0=np.array([-X,b,0.])
        H0=make_H('R1body_lat',1e-9,nu=nu); vv=H0(x0,k0)[1][0]/C0
        M=5e-4*b*vv*vv
        H=make_H('R1body_lat',M,nu=nu)
        try:
            a,t,y,v0=trace(H,x0,k0,X)
            alN=2*M/(b*vv**2)
            rows.append(dict(k0=kk,v=float(vv),ratio_to_Newton=a/alN, pred=(1-vv**2)*nu/np.tan(nu)))
        except Exception as e:
            rows.append(dict(k0=kk,v=float(vv),error=str(e)))
    res['body_lattice_R1'][nu]=rows
    print('lattice body nu',nu,[(r['k0'],round(r['v'],4),round(r.get('ratio_to_Newton',np.nan),4),round(r.get('pred',np.nan),4)) for r in rows],flush=True)
json.dump(res,open('<local-path>','w'),indent=1)
