#!/bin/zsh
# usage: shards.sh PART N  -- runs PART in N shell processes, then assembles
PART=$1; N=$2; PY=<local-path>
LOG=/private/tmp/the assistant-501/<local-path>
mkdir -p $LOG
cd <local-path>
for k in $(seq 0 $((N-1))); do SHARD=$k/$N $PY -u run.py $PART > $LOG/${PART}_$k.log 2>&1 & done
wait
SHARD=assemble $PY -u run.py $PART > $LOG/${PART}_assemble.log 2>&1
echo "$PART assembled: exit $?"
