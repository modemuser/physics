"""Run 1704 driver: runs the parts (or merges their saved json) into results.json.
partC: tower's affine step on E8 roots; partA: E13 lattice orbits; partA2: T-symmetrised walk on the pocket; partA3: commutant of the E12 spin walk;
partB, partB2: family step along proper time (isotropy); partD: link-permutation test, rung family matrices."""
import subprocess, json, sys, os
D='<local-path>'
parts=['partC','partA','partA2','partA3','partB','partB2','partD']
out={}
for p in parts:
    if '--rerun' in sys.argv or not os.path.exists(D+p+'.json'):
        subprocess.run(['<local-path>',D+p+'.py'],check=True)
    out[p]=json.load(open(D+p+'.json'))
if os.path.exists(D+'partC2.json'): out['partC2']=json.load(open(D+'partC2.json'))
json.dump(out,open(D+'results.json','w'),indent=1)
print('merged',list(out))
