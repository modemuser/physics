# Run 1271: three boxes on rings of NOT gates (BOT-193, BOT-192, BOT-203)

One round, exhaustive counts, exact integers, no random numbers. Definitions copied exactly from
run 1265 (nor_step, ring_gates, classify) and from TopDown/Floor/RingLinks (entryStep: gate 0 = NOR(x_{N-1}, f_t),
every other gate NOT of the one before; stream `six s t = (t+s) mod P < P/2`, generalised to clock period P).

## Searched first
registry.py find "ring period lcm", "return wire loop"; seen.py "erase entry clock", "ring joint period":
BOT-193, BOT-192, BOT-203 and their neighbours (BOT-160, 161, 164, 066) only; nothing else redoes these counts.

## Tested
1. BOT-193: for every pair (a, b), 1 <= a <= b <= 10, the two NOT rings side by side (2^(a+b) starts, all of
   them, run directly as one network): the set of joint least periods with counts, the largest one against
   lcm(ord a, ord b) with ord n = n (n even), 2n (n odd); whether every start's joint period equals the lcm of
   the two rings' own periods; the share at the largest period against the product of the two rings' own shares.
2. BOT-192: wirings W3 (x_i <- NOR(x_{i-1}, x_i)) and W4 (x_i <- NOR(x_{i-1}, x_{i-2}), n >= 3), n up to 20,
   every start: number of still states (period 1), starts that end still, starts that tick, periods.
3. BOT-203: loop of N NOT gates through one erase entry, stream of period P in {6, 12, 18} (111000, 111111000000,
   nine ones then nine zeros), N = 1..20, EVERY start x and EVERY phase s (the product graph x times phase,
   2^N * P states). Per (N, P): starts (x, s) whose gate sequence is eventually constant (still) and the
   periods of the eventual x-sequence for the rest.

## Predicted before
1. The largest joint period is lcm(ord a, ord b) for all 55 pairs; every start's joint period is the lcm of its
   rings' periods (the ring map is a permutation, so no lead-in); share at the largest period = product of shares.
2. W3: no still state for any n (hand: shown above in head), so no start is still. W4: still states exist
   exactly when 3 divides n (three of them, the pattern 100 repeated), none otherwise; starts ending still: I
   have no prediction beyond "some for 3 | n".
3. The record's rule at all three clocks: N odd never still; N even and P not dividing N: every (x, s) ends
   still (alternating state); P divides N: some starts tick. The record gives
   still fractions 1/8 at N = 6, 1/64 at 12, 1/512 at 18 for P = 6: predict 2^-(N/2) when 6 | N and P = 6 (all phases averaged).
   For P = 12 and 18 the first multiple is N = 12 and N = 18 (only these in range, N = 24, 36 are out): predict ticking starts exist.
   The still fraction for N a multiple of P at P = 12, 18: no prediction.

## Results (run.py, 16 s; post.py same round)
Scripts: `.venv/bin/python sims/run1271/run.py` then `post.py`; results.json, results_post.json, run.log.

1. BOT-193, all 55 pairs 1 <= a <= b <= 10, every start (up to 2^20), run as one network:
   - The largest joint period equals lcm(ord a, ord b) for all 55 pairs (ord n = n even, 2n odd). Prediction held.
   - Every start's joint period equals lcm of its two rings' own periods, all 55 pairs, all starts. Held.
   - (3, 8): joint periods {2: 8, 4: 24, 6: 24, 8: 480, 12: 72, 24: 1440} of 2048; 45/64 at 24. (the record's count, redone.)
   - FAILED PREDICTION: "share at the largest period = product of the rings' own longest-cycle shares". It holds in 20 of
     55 pairs and fails in 35. Reason, found by post.py (counts from the ring period tables match the direct counts in all
     55 pairs): the equality holds exactly when the pair (longest cycle, longest cycle) is the ONLY pair of ring periods whose
     lcm is the lcm of the orders ("lcm forces both onto their longest cycle"). Equal pairs: (1,1) (1,3) (1,4) (1,5) (1,7)
     (1,8) (1,9) (3,4) (3,5) (3,7) (3,8) (4,5) (4,7) (4,9) (5,7) (5,8) (5,9) (7,8) (7,9) (8,9). Fails e.g. (2,3), (3,6), (4,8), (10,10).
     The record's sentence is true for (3,8) and (5,4) and is not a general law ("any sizes" holds for the lcm of periods, not for the share).
2. BOT-192, W3 and W4, n up to 20, every start:
   - W3: no still state, no start ends still, for n = 1..20 (prediction held). Every start ticks.
   - W4 (n = 3..20): still states exist exactly when 3 | n, there are exactly 3 (prediction held); the starts ending still are exactly those
     3 states (starts_ending_still = 3 for every 3 | n; none otherwise, within 3..20). All other starts tick.
3. BOT-203, N = 1..20, P = 6, 12, 18, every x and every phase s (2^N * P states each):
   - N odd: no start ever still, all x-periods = P (all 3 clocks). N even, P not dividing N: every start ends still. N a multiple of P:
     some still, some ticking. The record's rule holds at all 60 (P, N), prediction held.
   - Still fractions (all starts, all phases): P = 6: N = 6 1/8, N = 12 1/64, N = 18 1/512 (as recorded). P = 12, N = 12: 1/64 (768 of 49152).
     P = 18, N = 18: 1/512 (9216 of 4718592). So the still fraction at N = P is 2^-(P/2) (1/8, 1/64, 1/512 for P = 6, 12, 18); at N = 12, P = 6 it is also 1/64.
   - Periods of the eventual x-sequence of the ticking starts: P = 6, N = 6: {6}; N = 12: {6, 12}; N = 18: {6, 18}; P = 12, N = 12: {12}; P = 18, N = 18: {18}. Gate 0 has the same periods as the whole x-sequence everywhere.
   - Prediction for N = 12 and 18 at P = 6 "2^-(N/2)" held. Prediction "ticking start exists at P = 12, 18" held.

## Slips
- My first share-equals-product prediction was wrong (above). The first draft of the notes had stray "??" text, removed.
## Limits
Box 1 is a direct simulation of a+b <= 20 bits. Box 3: N up to 20 only; P = 12 and 18 have one multiple in range (N = P). The clock is
taken as ones first (phase p < P/2 is 1) at every phase s; "ticks" = eventual x-sequence period above 1.
## What it is and is not
Exhaustive counts on given nets, no proof; Lean statements are where the exactness lives.
