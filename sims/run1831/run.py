"""Run 1831: reading B ("old labels, two turns"): scorecard. parta (g), partb (h charge, electron orbit), partc (masses, mixing). Exact where marked in lab_notes.md.
Usage: .venv/bin/python sims/run1831/run.py  ->  results.json, out.txt (about 40 s)"""
import os, sys, json
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np
from fractions import Fraction as Fr
import parta, partb, partc
def clean(o):
    if isinstance(o, dict): return {str(k): clean(v) for k, v in o.items()}
    if isinstance(o, (list, tuple, set, frozenset)): return [clean(v) for v in o]
    if isinstance(o, Fr): return str(o)
    if isinstance(o, (np.integer,)): return int(o)
    if isinstance(o, (np.floating,)): return float(o)
    if isinstance(o, (np.bool_,)): return bool(o)
    if isinstance(o, complex): return [o.real, o.imag]
    if isinstance(o, np.ndarray): return clean(o.tolist())
    return o
OUT = dict(item1_g=parta.RA, item45_hcharge_and_orbit=partb.RB, item23_masses_and_mixing=partc.RC)
json.dump(clean(OUT), open(os.path.join(HERE, "results.json"), "w"), indent=1)
print("wrote results.json")
