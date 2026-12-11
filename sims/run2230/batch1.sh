#!/bin/bash
# box convergence at a_B = 3 and 4 for n <= 4 (all four sectors)
cd <local-path>
P=../../.venv/bin/python
for cfg in "3 128" "3 192" "3 256" "4 256"; do
  set -- $cfg
  $P part2_atom.py $1 $2 eee 8
  $P part2_atom.py $1 $2 eeo 5
  $P part2_atom.py $1 $2 ooe 2
  $P part2_atom.py $1 $2 ooo 1
done
echo BATCH1 DONE
