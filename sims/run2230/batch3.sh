#!/bin/bash
# n <= 2 at larger Bohr radii; the 1s alone further out; the dipole
cd <local-path>
P=../../.venv/bin/python
$P contact.py
for cfg in "6 192" "8 256" "10 320" "12 384" "16 448"; do
  set -- $cfg
  $P part2_atom.py $1 $2 eee 2
  $P part2_atom.py $1 $2 eeo 1
done
$P part2_atom.py 24 384 eee 1
$P part2_atom.py 32 448 eee 1
for cfg in "4 128" "6 192" "8 256" "12 384"; do
  set -- $cfg
  $P part2_dipole.py $1 $2
done
echo BATCH3 DONE
