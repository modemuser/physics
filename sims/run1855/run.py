"""Run 1855: which SU(2)s of the map are the same one. Driver: runs partA..partF (each exact: integer root arithmetic, signed permutations, bracket structure constants)
and merges their outputs into results.json and out.txt. Works only inside sims/run1855. Parts:
 A: pairings of the root SU(2)s (weak alpha_2, gamma, theta, beta_j, steps, alpha_5), orbits under <W>, <H>, <W,H>, reflection distances
 B: <W,H> = W(E8) (order), W^k theta table, E12 group of the four ticks and link permutations (BFS)
 C: invariants / residues mod 2, 3 of that E12 group
 D: SU(2)_R partner of the weak root in SO(10) (D5), Y = T3R + (B-L)/2; tick-frame partner candidates
 E: the twelve neutral Higgs roots, 4x4 copy blocks from the bracket, duality (self-dual / anti-self-dual), quaternion triples vs the walk's L_a, R_a
 F: L_a, R_a on the eight wires, E7 test, pairings of four links, the three minus ones"""
import subprocess, json, sys, os
D = os.path.dirname(os.path.abspath(__file__))
res = {}; out = []
for p in 'ABCDEF':
    r = subprocess.run([sys.executable, os.path.join(D, 'part%s.py' % p)], capture_output=True, text=True, cwd='<local-path>')
    out.append('#### part %s (returncode %d)\n' % (p, r.returncode) + r.stdout + (r.stderr[-2000:] if r.returncode else ''))
    res[p] = json.load(open(os.path.join(D, 'part%s.json' % p)))['RES']
json.dump(res, open(os.path.join(D, 'results.json'), 'w'), indent=1, default=str)
open(os.path.join(D, 'out.txt'), 'w').write("\n".join(out))
print("done")
