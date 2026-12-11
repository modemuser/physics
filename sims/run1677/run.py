# driver for run 1677: runs the parts in order and merges res*.json into results.json
import subprocess,sys,json,glob
D='<local-path>'
for p in ['part12.py','part3.py','part4a.py','part4a2.py','part4bc.py','part4c_einstein.py','part5.py','part6.py']:
    subprocess.run([sys.executable,D+p],check=True)
json.dump({f.split('/')[-1]:json.load(open(f)) for f in sorted(glob.glob(D+'res*.json'))},open(D+'results.json','w'),indent=1)
