# run 1682 driver: runs the parts in order (each writes its own res*.json), then merges into results.json
import subprocess, json, sys, os
D='<local-path>'
PY='<local-path>'
if '--merge-only' not in sys.argv:
    for p in ['partA.py','partB.py','partC.py','partC2.py','partC3.py']:
        subprocess.run([PY,D+p],check=True,stdout=open(D+'out_'+p[:-3]+'.txt','w'),stderr=subprocess.STDOUT)
res={}
for n in ['resA','resB','resC','resC2','resC3']:
    res[n]=json.load(open(D+n+'.json'))
json.dump(res,open(D+'results.json','w'),indent=1)
print('merged',list(res))
