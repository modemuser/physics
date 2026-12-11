"""Run 1296 driver: what was run, in order (each part is its own script; outputs in this folder).
  lib.py     the ring: TopDown/Floor/GateOfThree step on bit words, one plain NOR (wall) at place 0 first tick of each lap of P ticks
  parta.py   exhaustive recurrent set, cycles, forgetting time, flips on held patterns (L=4..7 all; L=8 via run8.py)
  run8.py    L=8 configs (cap 20000 laps)
  partbd.py b  seeded L=7..64 cycle search + flips;   partbd.py d  flip streams every k ticks
  partc.py   merge times of one flip (seeded starts), L=7..64
  partt.py   tape: rebuild of the past, tape vs flip
Run from the repo root: .venv/bin/python sims/run1296/<script>.py   (partbd.py wrote partb.json, partd.json to the cwd; moved here)."""
import json,glob
res={f:json.load(open(f)) for f in ['parta_all.json','partb_list.json','partc.json','partd.json','partt.json','partb_trade.json']}
json.dump(res,open('results.json','w'),indent=1)
