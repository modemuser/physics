# run 1695: runs a.py b.py c.py d.py e.py and merges results.json
import subprocess, json, sys
base='<local-path>'
for s in 'abcde': subprocess.run(['<local-path>',base+s+'.py'],stdout=subprocess.DEVNULL,check=True)
r={s:json.load(open(base+f)) for s,f in zip('abcde',['a_results.json','b_results.json','c_results.json','d_results.json','e_results.json'])}
json.dump(r,open(base+'results.json','w'),indent=1,default=str)
print('merged')
