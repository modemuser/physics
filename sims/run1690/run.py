# driver: python run.py          merges the result files into results.json
#         python run.py rerun    reruns t1, t1b, t3, t4, t5 first (about 1 minute); t2b (T-matrix, 3D) and t2c (1D) are run by hand:
#         python t2b.py 12 net 0,0,1 0.4 ; python t2b.py 12 star 0,0,1 0.4 ; (also 1,1,1) ; python t2c.py > t2c.out
import subprocess, json, sys, glob
D='<local-path>'; PY='<local-path>'
if len(sys.argv)>1 and sys.argv[1]=='rerun':
    for t in ['t1','t1b','t3','t4','t5']: subprocess.run([PY,D+t+'.py'],cwd=D,check=True,capture_output=True)
res={}
for f in sorted(glob.glob(D+'res*.json')):
    res[f.split('/')[-1][:-5]]=json.load(open(f))
json.dump(res,open(D+'results.json','w'),default=float)
print('merged',list(res))
