"""Fetch CODATA's recommended values of the fundamental physical constants (NIST), into one table.

    python3 registry/data/fetch_codata.py      writes registry/data/codata_constants.csv

One plain GET of https://physics.nist.gov/cuu/Constants/Table/allascii.txt; every row kept as NIST gives it: the
quantity, the value and its standard uncertainty as printed (digit groups, '...' for a truncated exact value,
'(exact)'), the unit, and the value and uncertainty read as numbers. Nothing is changed in the values. Read by
physics.data.codata.
"""
import csv, os, re, urllib.request

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'codata_constants.csv')
URL = 'https://physics.nist.gov/cuu/Constants/Table/allascii.txt'


def number(text):
    t = text.replace(' ', '').replace('...', '')
    return '' if t in ('', '(exact)') else repr(float(t))


def main():
    req = urllib.request.Request(URL, headers={'User-Agent': 'physics-data/1.0'})
    with urllib.request.urlopen(req, timeout=60) as r:
        lines = r.read().decode('utf-8').splitlines()
    edition = next((l.strip() for l in lines[:12] if 'CODATA' in l), '')
    start = next(i for i, l in enumerate(lines) if l.startswith('-----')) + 1
    rows = []
    for l in lines[start:]:
        if not l.strip():
            continue
        parts = re.split(r'\s{2,}', l.strip())
        if len(parts) < 3:
            continue
        q, v, u = parts[0], parts[1], parts[2]
        unit = parts[3] if len(parts) > 3 else ''
        rows.append({'quantity': q, 'value_text': v, 'uncertainty_text': u, 'unit': unit,
                     'value': number(v), 'uncertainty': '0' if u == '(exact)' else number(u), 'edition': edition})
    with open(OUT, 'w', newline='') as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    print(len(rows), 'constants;', edition)


if __name__ == '__main__':
    main()
