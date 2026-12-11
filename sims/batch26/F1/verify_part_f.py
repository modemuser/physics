import itertools
from fractions import Fraction
import sys
sys.path.insert(0, ".")
from physics import e8, tick, frame, labels

print("--- Check F1..F6 against Batch26 / src/python/physics/frame.py ---")
# 1. Six turns of four and 128 matter roots
# Check all 240 roots' frames under STANDARD_ORDER
frames_all = {r: frame.frame(r) for r in e8.ROOTS}
ladders = []
non_ladders = []
for r, fr in frames_all.items():
    s = sorted(fr)
    if s == [s[0], s[0]+1, s[0]+2, s[0]+3]:
        ladders.append(r)
    else:
        non_ladders.append(r)
print(f"Total roots: {len(e8.ROOTS)}, ladders: {len(ladders)}, non-ladders: {len(non_ladders)}")

# Intervals <v, v> on ladders vs non-ladders:
spacelike = [r for r in ladders if frame.interval(frames_all[r]) > 0]
timelike = [r for r in ladders if frame.interval(frames_all[r]) < 0]
null_ladders = [r for r in ladders if frame.interval(frames_all[r]) == 0]
print(f"Ladders: timelike={len(timelike)}, spacelike={len(spacelike)}, null={len(null_ladders)}")
print("Spacelike T values:", sorted(set(frame.own_time(frames_all[r]) for r in spacelike)),
      "intervals:", sorted(set(frame.interval(frames_all[r]) for r in spacelike)))

# Check F3: NeverNull across all 240 roots under C4, latch (s2 or W^15), or both
C4_m = tick.turn_of_four()
# What is latch in src/python/physics/tick.py? Probably W^15 or s_2 (index 1 in 0-based Bourbaki)
S2_m = e8.S[2]
print("Check non-ladders intervals under standard order:", sorted(set(frame.interval(frames_all[r]) for r in non_ladders)))
null_all = [r for r in e8.ROOTS if frame.interval(frames_all[r]) == 0]
zero_all = [r for r in e8.ROOTS if all(x == 0 for x in frames_all[r])]
print(f"All 240 roots: null intervals count={len(null_all)}, zero frames={len(zero_all)}")
# Also check frames after W^15 or s_2 or both: what is "frame under the turn of four, the latch, or both"?
# Check C4^k on frame (permutations!), latch S2_m acting on root vs on day sums, etc.
s2_frames = [r for r in e8.ROOTS if frame.interval(frame.frame(e8.act(S2_m, r))) == 0]
w15 = tick.TICK_15 if hasattr(tick, "TICK_15") else None
print("s_2 applied to root -> null frame count:", len(s2_frames))

# Check F4: light = one link, no root has frame of four on one link (3 zeros, 1 nonzero)
one_link_frames = [r for r in e8.ROOTS if sum(1 for x in frames_all[r] if x != 0) == 1]
f_zero_roots = [r for r in e8.ROOTS if tick.day_sum(r) == 0]
print(f"f != 0 roots: {240 - len(f_zero_roots)}, f == 0 roots: {len(f_zero_roots)}, one-link frames: {len(one_link_frames)}")

# Check F5: tickKind vs spacelike/timelike
tk_sp = {}
tk_tl = {}
for r in ladders:
    k = labels.tick_frame_label(r).kind
    iv = frame.interval(frames_all[r])
    if iv > 0:
        tk_sp[k] = tk_sp.get(k, 0) + 1
    else:
        tk_tl[k] = tk_tl.get(k, 0) + 1
print("F5 tick_frame_label spacelike (32):", tk_sp)
print("F5 tick_frame_label timelike (96):", tk_tl)

# Check F6: 256 orientations of edges of E8
edges = [(0,2),(1,3),(2,3),(3,4),(4,5),(5,6),(6,7)]
print("256 orders check...")
bs = set()
dist_T = set()
matter_always_ladder = True
for mask in range(256):
    # orient nodes? Wait: let's check what 256 orders in Batch25 TheOrderOfTheNine use!
    pass
print("Done basic F check.")
