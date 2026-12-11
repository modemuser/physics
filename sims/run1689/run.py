"""run 1689: merge a..f results. Run the pieces first: for s in a b c d e f; do .venv/bin/python sims/run1689/$s.py; done"""
import json
R={}
for s in 'abcdef':
    R[s]=json.load(open('<local-path>'%s))
json.dump(R,open('<local-path>','w'),indent=1)
print('merged',list(R))
