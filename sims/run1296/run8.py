import json, parta
from parta import run
res=[]
for L,SH,P in [(8,[-1,1,-1],8),(8,[-1,1,-1],9),(8,[-1,1,-1],16),(8,[-1,1,-1],4),(8,[-1,1,-1],1)]:
    d=run(L,SH,P,cap=20000); res.append(d); print(json.dumps(d),flush=True)
    json.dump(res,open('<local-path>','w'),indent=1)
