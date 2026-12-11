"""Fetch the measured ground states of every nuclide from the IAEA Live Chart of Nuclides data service.

    .venv/bin/python registry/data/fetch_ground_states.py      writes registry/data/iaea_ground_states.csv

One request: https://nds.iaea.org/relnsd/v1/data?fields=ground_states&nuclides=all (ENSDF and AME/NUBASE evaluations, as the
service gives them). Nothing is changed in the rows. The table in the repository was fetched on 8 Dec 2026 by this request;
this script was written afterwards (9 Dec) to make the fetch repeatable, and has not been re-run against the stored file.
The other two tables (fetch_levels.py, fetch_gammas.py) read the nuclides from this one.
"""
import os, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
URL = 'https://nds.iaea.org/relnsd/v1/data?fields=ground_states&nuclides=all'
txt = ''
for attempt in range(3):
    p = subprocess.run(['curl', '-s', '--max-time', '120', '-A', 'Mozilla/5.0', URL], capture_output=True, text=True)
    txt = p.stdout
    if txt.lower().startswith('z,n,'):
        break
    time.sleep(3)
if not txt.lower().startswith('z,n,'):
    sys.exit('no table in the answer: ' + txt[:200])
out = os.path.join(HERE, 'iaea_ground_states.csv')
open(out, 'w').write(txt if txt.endswith('\n') else txt + '\n')
print('ground states written:', txt.count('\n') - 1, 'rows to', out)
