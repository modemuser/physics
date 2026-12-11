import json,glob
r={}
for f in sorted(glob.glob('<local-path>')):
    r[f.split('/')[-1][:-5]]=json.load(open(f))
json.dump(r,open('<local-path>','w'),indent=1)
print(list(r))
