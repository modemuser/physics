"""Run 1334 extension (same round, added after seeing the first output): rotor and parity tags at more rounds."""
import json
src = open('<local-path>').read().split('out = {"part1"')[0]
exec(src)
res = {}
for rule, W0, K in [('rotor', 1, 5), ('rotor', 1, 6), ('rotor', 2, 4), ('rotor', 3, 3), ('parB2', 1, 5), ('parB3', 1, 5), ('rotor', 3, 4)]:
    r = part1(rule, W0, K, cap=60000)
    res[f"{rule},W0={W0},K={K}"] = r
    print("EXT", rule, W0, K, r, flush=True)
json.dump(res, open('<local-path>', 'w'), indent=1)
