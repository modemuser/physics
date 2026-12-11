"""Fetch the measured gamma transitions (energies, multipolarities, mixing ratios, reduced strengths B(E1), B(E2), B(M1), B(M2)) of every nuclide from the IAEA Live Chart of Nuclides data service.

    .venv/bin/python registry/data/fetch_gammas.py      writes registry/data/iaea_gammas.csv

One request a nuclide (the service gives levels only for a named nuclide), for every nuclide of iaea_ground_states.csv,
half a second apart. Source: https://nds.iaea.org/relnsd/v1/data?fields=gammas&nuclides=<A><symbol> (ENSDF evaluations).
Energies are in keV. Nothing is changed in the rows; they are joined under one header.
"""
import csv, os, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
rows = list(csv.DictReader(open(os.path.join(HERE, 'iaea_ground_states.csv'))))
out = os.path.join(HERE, 'iaea_gammas.csv')
head, n, bad = None, 0, []
with open(out, 'w') as f:
    for i, r in enumerate(rows):
        nuc = f"{int(r['z']) + int(r['n'])}{r['symbol'].lower()}"
        url = f'https://nds.iaea.org/relnsd/v1/data?fields=gammas&nuclides={nuc}'
        txt = ''
        for attempt in range(2):
            p = subprocess.run(['curl', '-s', '--max-time', '60', '-A', 'Mozilla/5.0', url], capture_output=True, text=True)
            txt = p.stdout
            if txt.startswith('z,n,'):
                break
            time.sleep(1)
        if not txt.startswith('z,n,'):
            bad.append(nuc); continue
        lines = txt.strip().split('\n')
        if head is None:
            head = lines[0]; f.write(head + '\n')
        for l in lines[1:]:
            f.write(l + '\n'); n += 1
        if i % 200 == 0:
            print(i, len(rows), nuc, n, flush=True)
        time.sleep(0.5)
print('transitions written:', n, '| nuclides with no answer:', len(bad), bad[:40])
