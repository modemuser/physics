import sys; sys.argv=['x']
src=open('<local-path>').read().split('# ---- (a) involution')[0]
exec(src)
def rand_dirs(n):
    v=rng.normal(size=(n,3)); return v/np.linalg.norm(v,axis=1)[:,None]
RD=rand_dirs(24)
res={}
for kk in (0.05,0.1,0.2):
    row={}
    pl=np.array([rest_band_track(d*kk,nu)-nu for d in RD])
    row['plain phi(k)-phi(0): mean, (max-min)/mean']=[float(pl.mean()),float((pl.max()-pl.min())/pl.mean())]
    for kind in ('avg','c'):
        for n in (0,1):
            o0=omega_of(np.zeros(3),nu,kind,n)[1]
            ds=np.array([np.log(omega_of(d*kk,nu,kind,n)[1]/o0) for d in RD])
            row[f'{kind} branch{n} ln sigma(k)/sigma(0): mean, (max-min)/|mean|, mean/k^2']=[float(ds.mean()),float((ds.max()-ds.min())/abs(ds.mean())),float(ds.mean()/kk**2)]
    res[kk]=row; print(kk,row)
json.dump(res,open('<local-path>','w'),indent=1)
