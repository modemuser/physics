"""Run 249: collect audit, transport and rotation reports into results/summary.json for the dashboard."""
from __future__ import annotations

import glob
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, 'results')


def load(p):
    try:
        with open(p) as f:
            return json.load(f)
    except Exception:
        return None


def main():
    out = dict(audit=load(os.path.join(RES, 'audit_box.json')), transport=[], msd=[], reports={})
    for p in sorted(glob.glob(os.path.join(RES, 'transport_*.json'))):
        d = load(p)
        if d:
            out['transport'].append({k: v for k, v in d.items() if not k.startswith('curve')} | {'file': os.path.basename(p)})
    for p in sorted(glob.glob(os.path.join(RES, 'msd_*.json'))):
        d = load(p)
        if d:
            out['msd'].append({k: v for k, v in d.items() if k != 'msd_per_axis'})
    for p in sorted(glob.glob(os.path.join(RES, '*_report.json'))):
        d = load(p)
        if d:
            out['reports'][d['name']] = d
    out['verdict'] = load(os.path.join(RES, 'verdict.json'))
    with open(os.path.join(RES, 'summary.json'), 'w') as f:
        json.dump(out, f)
    print('summary:', len(out['transport']), 'transport,', len(out['msd']), 'msd,', len(out['reports']), 'reports')


if __name__ == '__main__':
    main()
