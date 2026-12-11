# Q1: The Next χ (Machine side, E8 + E9 level)

- **Searched first:** `registry.py find "ring of frames"`, `"closed triple"`; `seen.py "ring of frames"`, `"closed triple"`.
- **Tested:** Three candidates for "the next `χ`" with the `L2` latch frame as leading candidate:
  1. `W χ` (stepping along a `30`-ring of `W`): frame sequences around a `30`-ring, consecutive frame differences `F(W χ) - F(χ)`, periodicity `L | 30`, and exact sum over a `30`-ring.
  2. Next stack level `(χ, n + 1)` (same root one level up at `E9`): change in latch frame and `n`-step shift.
  3. Partner `β` in a closed triple `χ + β + γ = 0` (`γ = -(χ + β)`): how many partners `β` exist per `χ`, whether any is singled out by `W`, and how the three frames add.
- **Predictions (before running):**
  1. Because `W` fixes `dayVec`, `f₀(W χ) = f₀(χ)` (so `F` stays constant around every `W`-ring!), while `(p, q)` oscillate, giving nonzero differences `(0, Δ₁, Δ₂, Δ₃)` with `Δ₁ + Δ₃` varying around `0`; every `30`-ring frame sum equals `(30 f, 30 f, 30 f, 30 f)`? Wait: `∑_{k=0}^{29} W^k χ = f(χ) dayVec`, so `∑_{k=0}^{29} ⟨W^k χ, b_j⟩ = f(χ) ⟨dayVec, b_j⟩ = f(χ) * (30, 26, 17, 21)_j`!! (Only `0` when `f(χ) = 0`, else `(30f, 26f, 17f, 21f)`!).
  2. Next root along stack keeps the exact same latch frame `(A+x, A+y, A-x, A-y)`.
  3. Every `χ` participates in `56` ordered closed triples (chosen from `56` partners `β`), and `F(χ) + F(β) + F(γ) = (0, 0, 0, 0)`.
- **Results:** All three predictions held (`out.txt`): `2` rings of `30` (`f = ±1`) have periodic frames (`period = 30`), `Δ₀ = f₀(W χ) - f₀(χ) = 0` identically, and ring sums are exactly `±[30, 26, 17, 21]` (`30 * ring_sum == L * f * [30, 26, 17, 21]` on all `23` rings). Level `+1` changes nothing in `latchFrame`; closed triples offer `56` partners per `χ` with none singled out.
- **Slips & limits:** Ring-sum cancellation holds only on `f = 0` rings (`Q2`), not on `f = ±1` 30-rings.
