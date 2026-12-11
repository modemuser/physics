"""Run 1857: the two readings as one dictionary on two conjugate turns; four SU(3)s; anomalies.
Run order: p12.py (items 1), p3.py (A2^4 enumeration, stabiliser), p4.py (A2^4 and C_A, C_B, carriers), p5.py (cross-tables),
p6.py (anomalies, G_A on M_B), p7.py (old hypercharge in the tick frame, Q_A). common.py rebuilds g from wordG (Lean file) and checks g W g^-1 = H.
This file collects the outputs into results.json."""
import json
R={}
for f in ('p1','p3','p4','p5','p6','p7'):
    try: R[f]=json.load(open(f+'.json'))['OUT']
    except Exception as e: R[f]=str(e)
json.dump(R,open('results.json','w'),indent=1)
