# driver: runs the probes t1..t7 and assembles results.json (all paths absolute)
import subprocess, json, os, sys
D='<local-path>'; PY='<local-path>'
env=dict(os.environ,OMP_NUM_THREADS='2')
runs=[('t1.py',{}),('t2.py',{}),('t3.py',{}),('t4.py',{}),('t5.py',{}),('t5b.py',{}),('t6.py',{}),
      ('t7.py',{'NN':'64','K0':'0.8','SS':'4.0','TAG':'_k08'}),('t7.py',{'NN':'96','K0':'0.3','SS':'6.0','TAG':'_k03'})]
for f,e in runs:
    tag=e.get('TAG','')
    out=open('%s/%s%s.out'%(D,f[:-3],tag),'w')
    subprocess.run([PY,'%s/%s'%(D,f)],cwd=D,env=dict(env,**e),stdout=out,stderr=subprocess.STDOUT)
    out.close()
res={}
for f in ('results_t5.json','results_t6.json','results_t7_k08.json','results_t7_k03.json'):
    p='%s/%s'%(D,f)
    if os.path.exists(p): res[f[:-5]]=json.load(open(p))
json.dump(res,open(D+'/results.json','w'),indent=1)
print('done')
