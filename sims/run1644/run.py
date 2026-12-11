# driver: runs the parts in order (each writes its own res*.json); results.json merges them.
import subprocess,json,glob,sys
for p in ['partA.py','partB.py','partD.py','partE.py']:
    subprocess.run([sys.executable,p],cwd='<local-path>',check=True)
subprocess.run([sys.executable,'partF.py','3','0.0,0.05,0.2,0.5,1.0','60'],cwd='<local-path>',check=True)
subprocess.run([sys.executable,'partF.py','4','0.2','24'],cwd='<local-path>',check=True)
out={f:json.load(open(f)) for f in sorted(glob.glob('<local-path>'))}
json.dump(out,open('<local-path>','w'))
