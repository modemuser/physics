#!/bin/sh
# run2143: the full run, in order.  Writes progress.json (dashboard.html) and results.json.
cd "$(dirname "$0")"
PY=../../.venv/bin/python
rm -f progress.json results.json
for s in run_basic run_damage run_carrier run_glider run_sq3b; do
  /usr/bin/time -p $PY $s.py > out_$s.txt 2> time_$s.txt
done
