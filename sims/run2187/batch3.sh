#!/bin/sh
# run2187 batch 3 (in parallel with batch 2): the cut's effect (qc = 0.8, 1.4 at L = 96) and the whole zone (L = 48)
cd <local-path>
PY=<local-path>
for way in V S; do $PY run.py A4 48 2 0.7853981634 $way 40 0; done
for qc in 0.8 1.4; do for set in "2 0.7853981634" "3 0.7853981634"; do for way in V S; do
  $PY run.py A4 96 $set $way 28 $qc
  $PY run.py B 96 $set $way 16 $qc
done; done; done
