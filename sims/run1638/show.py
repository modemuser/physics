import json,sys,numpy as np
f=sys.argv[1]; r=json.load(open(f))
for x in sorted(r,key=lambda x:(x['tag'],-x['gamma'],x['Lq'],abs(complex(x['k'][0])))):
    ev=[complex(*e) for e in x['ev']]
    k=complex(x['k'][0]) if isinstance(x['k'][0],str) else x['k'][0]
    print(x['tag'],'g',x['gamma'],'Lq',x['Lq'],'k',x['k'][:2], 'ev:',' '.join(f"{e.real:.5f}{e.imag:+.4f}j" for e in ev[:6]))
