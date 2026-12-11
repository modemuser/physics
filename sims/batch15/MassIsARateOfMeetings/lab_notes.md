# B1 MassIsARateOfMeetings: pre-registered lab notes

## Searched first
- `scripts/registry.py find "mass" "rate"`: 424 partial hits (mostly `WAL-090` quarter turn max mass, `CRY-1114`, `CRY-1140`, `CRY-1141`).
- `scripts/seen.py "meetings" "swap"`: `WAL-090` (quarter turn swaps time/space), `CRY-645`, `CRY-1140`.
- `scripts/registry.py find "all or nothing"` / `scripts/seen.py "all-or-nothing" "swap"`: 0 hits.
- Read: `the working rules` ("a body is two or more chi that keep meeting, and the more rarely they meet the lighter it is"), `notes/batch15/the reviewer-PROMPT.md`, `notes/batch15/QUEUE.md`, `sims/batch14/GenerationsOnTheWalk/run.py`.

## Tested
Replace the small constant swap `M(m) = cos(m) I - i sin(m) X_16` at every tick by the all-or-nothing swap `M(pi/2) = -i X_16` when a meeting condition holds at tick `t`, and `M(0) = I_16` otherwise, over a 30-tick day (`W` in Reading A, and `H` comparison for bit condition in Reading B):
1. Condition (i): Higgs link present (`{3,4}`, triangle `{0,1,2}`, pentagon) in two variants:
   - (i-a) Co-moving pair `(a_t, b_t) = (W^t a_0, W^t b_0)` whose sum `-(a_t + b_t)` lands on a present Higgs link `h in H_fixed`.
   - (i-b) Root `a_t = W^t a_0` meets ANY partner `b` via a present Higgs link `h in H_fixed` (`a_t + b + h = 0`).
2. Condition (ii): Left hand running forward (`a_t = W^t a_0`) and right hand running backward (`b_t = W^-t b_0`) meet via a present `h` (`a_t + b_t + h = 0`).
3. Condition (iii): Bit condition (`g(a_t) == 0` empty tick vs `g(a_t) != 0` carrying tick).
4. Walk day operator `W_day(q) = prod_{t=29}^0 M(m_t) U_16(g_t q)` (both with `q = 0` and small `q` along `[1,0,0]`, `[1,1,1]/sqrt(3)`), plus second-order mediated meetings on `{3,4}` + `{2,3}`.

## Predictions (written BEFORE running)
1. **Non-commutativity deviation from `p * pi/2`:** Because `X_16` does NOT commute with `U_16(0) = blk(Rev S8, S8 Rev)` (wait: `U_16(0)^2 = I`? Let's check: `[X_16, U_16(0)]`!), the day operator's rest frequency per tick `omega_0 = |angle|/30` will NOT simply equal `p * pi/2` for arbitrary 0/1 sequences; instead it will depend on the spacing/parity of swap ticks (`s_t`), and only when `M(-i X_16)` acts at even/commuting intervals or small `p` will `omega_0` track `p` monotonically, with possible `0` or `pi/30` anomalies when two `-i X_16` swaps cancel.
2. **Condition (i-a) co-moving:** For `{3,4}`, a co-moving pair `(a_0, b_0)` whose Higgs `h_0` lies on a length-10 `L` or `Lbar` ring visits `{3,4}` a fixed fraction of ticks (expected `1/10` or `2/10` = `3/30` or `6/30` if `h_0` is in that ring's orbit, and `0/30` if `h_0` is in the other `L` ring!). So adjacent vs non-adjacent `L` pairs get DIFFERENT meeting shares (`0` vs `1/5`), whereas generations `{0,1,2}` inside the same `W`-orbit get the SAME share over a full day (since `W` cycles places).
3. **Condition (i-b) place-hit:** For `Q, u^c` with `{3,4}` active, any root visits `{3,4}` `2/5 = 12/30` of ticks (`p = 2/5`); for `e^c` with `{3,4}`, `e^c` at `{0,1,2}` couples to `{3,4}`, giving `3/5 = 18/30` (`p = 3/5`); for triangle `{0,1,2}`, `Q, u^c` hit `3/5` while `e^c` hits `{0,1,2}` when complementary pair lies in `{0,1,2}` (`3/5`). Generations inside the same `W`-orbit still share one day rate.
4. **Condition (ii) counter-rotating `W` vs `W^-1`:** Because `a_t = W^t a_0` and `b_t = W^-t b_0` move in opposite directions, their relative phase on the 5-cycle advances by `2` places per tick (`2t mod 5`), hitting a fixed link at specific coincidence ticks (`gcd(2, 5) = 1`), giving rates that CAN differ by relative starting offset (generation index vs partner!).
5. **Condition (iii) bit condition:** `g = 0` has shares `alpha_R = #{g=0}/L` from Batch 14 B7 (`1/2` on `L, Lbar`, different on `Q, u^c, d^c, e^c`), so `e^c` (`L=5`, bit pattern? at least one `0`) and `Q` (`L=30`) get distinct rates `p * pi/2`, independent of generation within a ring.
6. **Second-order mediated meetings:** A state coupled only indirectly through a heavy state will NOT simply give `p_1 * p_2` when `m = pi/2` (complete swap gives `O(1)` mixing at `pi/2`, not perturbative `lambda^2`).
