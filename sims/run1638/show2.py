import json,sys,numpy as np
r=json.load(open(sys.argv[1]))
def kx(x):
    k=x['k'][0]; return abs(complex(k))
for tag in ('small',):
    for gam in (1.0,0.5,0.3,0.1):
        rows=sorted([x for x in r if x['tag']==tag and x['gamma']==gam],key=kx)
        print('gamma',gam, ' (k, (1-lam0)/k^2, next ev):')
        for x in rows:
            ev=[complex(*e) for e in x['ev']]; k=kx(x)
            print('  k=%.2f  D=%.6f  |lam| top: %s'%(k,(1-ev[0].real)/k**2,' '.join(f"{abs(e):.4f}" for e in ev[:5])), ' imag0 %.1e'%ev[0].imag)
