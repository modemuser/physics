#!/bin/zsh
cd <local-path>
P=.venv/bin/python; M=0.7853981634
for w in V S; do $P -u sims/run2185/run.py A 32 2 $M $w 22; done
for w in V S; do $P -u sims/run2185/run.py A 48 2 $M $w 22; done
for w in V S; do $P -u sims/run2185/run.py A 64 2 $M $w 22; done
