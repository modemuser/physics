# driver: runs the five steps in order (each imports sims/run1670/lib70.py); see lab_notes.md
import subprocess, json, sys
for s in ['a.py','b.py','c.py','d.py','e.py']:
    subprocess.run(['<local-path>','<local-path>'+s],cwd='<local-path>',check=True,stdout=subprocess.DEVNULL)
R={}
for f in ['a_results.json','b_results.json','d_results.json','e_results.json']:
    R[f]=json.load(open('<local-path>'+f))
json.dump(R,open('<local-path>','w'),indent=1)
