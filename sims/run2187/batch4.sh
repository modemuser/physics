#!/bin/sh
# run2187 batch 4: the whole zone (all valleys, the walk's four positive spin-1/2 bands everywhere), more states,
# the Gamma valley's levels read by their momentum share
cd <local-path>
PY=<local-path>
for way in S V; do /usr/bin/time -l $PY run.py A4 48 2 0.7853981634 $way 64 0 _k64; done
for way in S V; do /usr/bin/time -l $PY run.py A4 64 2 0.7853981634 $way 64 0 _k64; done
for way in S V; do /usr/bin/time -l $PY run.py A4 64 3 0.7853981634 $way 96 0 _k96; done
