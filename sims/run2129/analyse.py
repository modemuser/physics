import numpy as np,json,itertools,dash
grid=list(itertools.product([0.01,0.005,0.0025],[0.1,0.5],[0.25,1.0]))
re=np.load('res_eih.npy');out=[];lines=[]
for arm in ('A','B1','B2'):
    r=np.load(f'res_{arm}.npy');r0,r4=r[:12],r[12:]
    cs=4*(r0-re)/(r0-r4)
    for e in (0.1,0.5):
        for q in (0.25,1.0):
            k=[i for i,g in enumerate(grid) if g[1]==e and g[2]==q];x=np.array([grid[i][0] for i in k]);y=cs[k]
            quad=np.polyval(np.polyfit(x,y,2),0.);lin=np.polyval(np.polyfit(x[1:],y[1:],1),0.)
            row=dict(arm=arm,e=e,q=q,c=[float(z) for z in y],quad=float(quad),lin=float(lin),
                     r0_over_eih=[float(z) for z in (r0/re)[k]],r4_over_eih=[float(z) for z in (r4/re)[k]])
            out.append(row);lines.append(f"{arm:3s} e={e} q={q}: c* = "+", ".join(f"{z:.3f}" for z in y)+f"  -> quad {quad:.3f}  lin {lin:.3f}   arm(c=0)/EIH = "+", ".join(f"{z:.4f}" for z in (r0/re)[k]))
json.dump(out,open('cstar.json','w'),indent=1);dash.write();print("\n".join(lines))
# compare A with run2128's D
d=json.load(open('../run2128/res.json'))
print("A minus run2128 D, c* per grid point:",[round(o['c'][i]-[z['c'] for z in d if z['e']==o['e'] and z['q']==o['q']][i],4) for o in out if o['arm']=='A' for i in range(3)])
