# driver: reruns t1..t7 (each writes resN.json) and merges into results.json
import subprocess, json, sys
D='<local-path>'
PY='<local-path>'
for t in ['t1','t2','t4','t5','t6','t7']:
    subprocess.run([PY,D+t+'.py'],cwd=D,check=True,capture_output=True)
res={}
for n in ['1','2','4','5','6','7']:
    res['res'+n]=json.load(open(D+'res%s.json'%n))
json.dump(res,open(D+'results.json','w'),indent=1)
print('merged')
