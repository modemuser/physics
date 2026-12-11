#!/bin/sh
# run2194 batch 2: r_v = 0.85; a deeper well (D = 0.15) at 0.8, 0.9 so N = 4 is bound; box (L = 80, 112);
# cut (qc = 1.1 at L = 80); Yukawa (net's kernel screened, mu = 1/8, 1s matched to Woods-Saxon r_v = 0); the walk A4 (L = 80).
# One process at a time.
cd <local-path>
PY=<local-path>
/usr/bin/time -l $PY run.py scan B 96 0.8 ws:24:2.4 0.10 100 0.85
/usr/bin/time -l $PY run.py scan B 96 0.8 ws:24:2.4 0.15 100 0,0.8,0.9
/usr/bin/time -l $PY run.py scan B 80 0.8 ws:24:2.4 0.10 100 0,0.9
/usr/bin/time -l $PY run.py scan B 112 0.8 ws:24:2.4 0.10 100 0.9
/usr/bin/time -l $PY run.py scan B 80 1.1 ws:24:2.4 0.10 100 0.9
/usr/bin/time -l $PY run.py scan B 80 1.1 yk:0.125:0 1.0 60 0,0.9 -0.088584
/usr/bin/time -l $PY run.py scan A4 80 0.8 ws:24:2.4 0.10 120 0,0.9
echo BATCH2 DONE
