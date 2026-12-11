#!/bin/zsh
cd <local-path>
PY=<local-path>
for a in 8 6 4; do
  for spec in "eee 2" "eeo 1"; do
    p=${spec% *}; k=${spec#* }
    [ -f vec/a${a}_L256_${p}.npz ] || $PY solve.py $a 256 $p $k
  done
done
echo DONE
