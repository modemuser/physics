#!/bin/zsh
cd <local-path>
P=.venv/bin/python; M=0.7853981634
for w in V S; do $P -u sims/run2185/run.py B 64 2 $M $w 12; done
for w in V S; do $P -u sims/run2185/run.py B 96 2 $M $w 30; done
for a in 3 4; do for w in V S; do $P -u sims/run2185/run.py B 96 $a $M $w 12; done; done
for m in 0.5 1.1; do for w in V S; do $P -u sims/run2185/run.py B 96 3 $m $w 12; done; done
