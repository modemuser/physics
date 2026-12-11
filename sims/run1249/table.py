"""Tables for lab_notes.md from results/q2.json, q3.json, q4.json."""
import json
R = 'sims/run1249/results/'
q2 = json.load(open(R + 'q2.json'))
for kind in ('light-long', 'light-k0.3', 'light-short', 'body', 'light-wide'):
    rows = [r for r in q2 if r['kind'] == kind]
    print(f"\n{kind}: s_min w | band share | entered | back early | back total | through | held | held/entered | deepest place")
    for r in rows:
        g = f" guess back {r['guess_back']:.4f} 2s/(1+s) {2*r['s_min']/(1+r['s_min']):.4f}" if 'guess_back' in r else ''
        print(f"  {r['s_min']:.2f} {r['w']:2d} | {r['band_share']:.4f} | {r['entered']:.4f} | {r['back_early']:.4f} | {r['back_total']:.4f} | "
              f"{r['through']:.4f} | {r['held']:8.1f} | {r['held_given_entered']:9.1f} | {r['deepest_place']}{g}")
for q in ('q3', 'q4'):
    print('\n' + q)
    for r in json.load(open(R + q + '.json')):
        print(' ', {k: (round(v, 4) if isinstance(v, float) else v) for k, v in r.items()})
