import json
R={}
for s in ('a','a2','b','c'): R[s]=json.load(open('<local-path>'%s))
json.dump(R,open('<local-path>','w'),indent=1)
print('merged',list(R))
