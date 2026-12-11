import sys, json, numpy as np
sys.argv=['x']
exec(open('<local-path>').read().split("rng=np.random")[0])
rng=np.random.default_rng(5); eps=1e-5; out=[]
for kscale in (0.05,0.3,1.0):
    for trial in range(4):
        k=rng.normal(size=3); k=k/np.linalg.norm(k)*kscale; om=omega(k)
        w=np.zeros(3)
        for ax in range(3):
            a=np.zeros(3); a[ax]=1
            p0=phases(Vst(k,S8)); i0=match(p0,[om])[0]
            pp=phases(Vst(k,Snew(eps,a))); pm=phases(Vst(k,Snew(-eps,a)))
            w[ax]=np.angle(np.exp(1j*(pp[match(pp,[p0[i0]])[0]]-pm[match(pm,[p0[i0]])[0]])))/(2*eps)
        cosang=w@k/np.linalg.norm(w)/np.linalg.norm(k)
        out.append((kscale,float(np.linalg.norm(w)/kscale),float(cosang)))
        print('|k|',kscale,'|w|/|k| =',round(np.linalg.norm(w)/kscale,5),'cos(angle w,k) =',round(cosang,5))
json.dump(out,open('<local-path>','w'))
