"""Fetch the Particle Data Group's summary values for every particle the PDG API lists, into one table.

    python3 registry/data/fetch_pdg.py                writes registry/data/pdg_summaries.csv
    python3 registry/data/fetch_pdg.py --all-values   writes registry/data/pdg_all_values.csv

Walks the API's particle ids (S: stable and leptons, bosons; Q: quarks; M: mesons; B: baryons) by plain GET of
https://pdgapi.lbl.gov/summaries/<id> and keeps every property of every particle it finds, one row each, as the API gives
it (the first PDG value: OUR AVERAGE, OUR FIT, OUR EVALUATION or a limit). An id the API does not know is skipped.
Nothing is changed in the values. Read by physics.particles.measured.

Some properties carry more than one PDG value, each with a comment (the neutrino mixing's theta_23 and Delta m^2_32,
fitted once per mass ordering, the inverted first). With --all-values the nodes in ALL_VALUES_NODES are fetched one at
a time (the PDG asks for fewer than two requests a second) and every value of every property is kept with its comment.

Not in the PDG's REST service, which serves the summary tables and the listings (run 2574): the CKM magnitudes other
than |V_cb| (node S052) and |f_LV V_tb| (node Q007), the Wolfenstein parameters, the Jarlskog invariant, alpha_s(M_Z)
and alpha(M_Z); they are in the PDG's review.
"""
import csv, json, os, sys, time, urllib.error, urllib.request
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'pdg_summaries.csv')
RANGES = {'S': 140, 'Q': 130, 'M': 300, 'B': 200}
ALL_VALUES_NODES = ('S067',)     # Neutrino Mixing
ALL_OUT = os.path.join(HERE, 'pdg_all_values.csv')
ALL_COLS = ['particle_id', 'particle', 'pdgid', 'description', 'index', 'value', 'error_positive', 'error_negative',
            'unit', 'value_text', 'is_limit', 'type', 'comment', 'edition']
COLS = ['particle_id', 'particle', 'pdgid', 'description', 'value', 'error_positive', 'error_negative', 'unit',
        'value_text', 'is_limit', 'type', 'edition']


def get(pid):
    req = urllib.request.Request(f'https://pdgapi.lbl.gov/summaries/{pid}', headers={'User-Agent': 'physics-data/1.0'})
    for attempt in range(3):
        try:
            with urllib.request.urlopen(req, timeout=30) as r:
                return json.loads(r.read().decode('utf-8'))
        except urllib.error.HTTPError as e:
            if e.code in (400, 404):
                return None
        except Exception:
            pass
        time.sleep(2)
    return None


def main():
    ids = [f'{letter}{i:03d}' for letter, n in RANGES.items() for i in range(1, n + 1)]
    with ThreadPoolExecutor(max_workers=6) as pool:          # six requests at a time
        answers = list(pool.map(get, ids))
    rows, seen = [], 0
    for pid, d in zip(ids, answers):
        if not d or d.get('status_code') != 200:
            continue
        seen += 1
        for p in (d.get('summaries') or {}).get('properties', []):
            v = (p.get('pdg_values') or [{}])[0]
            rows.append({'particle_id': pid, 'particle': d.get('description', ''), 'pdgid': p.get('pdgid', ''),
                         'description': p.get('description', ''), 'value': v.get('value', ''),
                         'error_positive': v.get('error_positive', ''), 'error_negative': v.get('error_negative', ''),
                         'unit': v.get('unit', ''), 'value_text': v.get('value_text', ''),
                         'is_limit': bool(v.get('is_limit', False)), 'type': v.get('type', ''),
                         'edition': d.get('edition', '')})
    if not rows:
        sys.exit('nothing fetched')
    with open(OUT, 'w', newline='') as f:
        w = csv.DictWriter(f, fieldnames=COLS)
        w.writeheader()
        w.writerows(rows)
    print(f'{seen} particles, {len(rows)} properties written to {OUT}')


def all_values():
    rows = []
    for node in ALL_VALUES_NODES:
        d = get(node)
        time.sleep(1)
        if not d or d.get('status_code') != 200:
            sys.exit(f'{node} not fetched')
        for p in (d.get('summaries') or {}).get('properties', []):
            for i, v in enumerate(p.get('pdg_values') or []):
                rows.append({'particle_id': node, 'particle': d.get('description', ''), 'pdgid': p.get('pdgid', ''),
                             'description': p.get('description', ''), 'index': i, 'value': v.get('value', ''),
                             'error_positive': v.get('error_positive', ''),
                             'error_negative': v.get('error_negative', ''), 'unit': v.get('unit', ''),
                             'value_text': v.get('value_text', ''), 'is_limit': bool(v.get('is_limit', False)),
                             'type': v.get('type', ''), 'comment': v.get('comment', ''),
                             'edition': d.get('edition', '')})
    with open(ALL_OUT, 'w', newline='') as f:
        w = csv.DictWriter(f, fieldnames=ALL_COLS)
        w.writeheader()
        w.writerows(rows)
    print(f'{len(ALL_VALUES_NODES)} nodes, {len(rows)} values written to {ALL_OUT}')


if __name__ == '__main__':
    all_values() if '--all-values' in sys.argv[1:] else main()
