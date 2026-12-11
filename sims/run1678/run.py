"""run1678: what gives the family coupling a phase? Run from repo root: .venv/bin/python sims/run1678/run.py
Executes lib-using parts b,c,d,e,f,g,h in order and merges their json into results.json."""
import subprocess, json, glob
base='<local-path>'
for p in 'bcdefgh':
    subprocess.run(['<local-path>',base+p+'.py'],stdout=subprocess.DEVNULL,cwd='<local-path>')
out={}
for f in sorted(glob.glob(base+'?_results.json')): out[f.split('/')[-1]]=json.load(open(f))
json.dump(out,open(base+'results.json','w'),indent=1,default=str)
