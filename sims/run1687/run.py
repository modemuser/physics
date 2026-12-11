"""run 1687 driver: runs parts A-F in order (each writes resX.json) and merges into results.json.
A lattice M13 exact (sympy); B geometry, forms, pair-count dictionary (sympy); C walk bands/speeds (numpy);
D characters, moments, frozen sector; E pocket V of run 1614 projected to M13; F Cl(5) Dirac root, pair continuum, ladder."""
import subprocess, json, sys
D='<local-path>'
for p in 'ABCDEF':
    subprocess.run(['<local-path>',D+'part%s.py'%p],check=True)
out={p:json.load(open(D+'res%s.json'%p)) for p in 'ABCDEF'}
json.dump(out,open(D+'results.json','w'),indent=1)
