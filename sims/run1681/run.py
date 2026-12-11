import subprocess,json
for f in 'abc':
    subprocess.run(['<local-path>','<local-path>'%f],check=True,cwd='<local-path>')
R={}
for f in 'abc': R.update(json.load(open('<local-path>'%f)))
json.dump(R,open('<local-path>','w'),indent=1,default=str)
