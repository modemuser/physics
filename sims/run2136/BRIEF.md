# run2136 brief: the history of meetings is the state — locality from who met whom (7 Dec, discussion)

Not started.

## our picture (7 Dec, discussion)
"Every chronon can meet almost half the universe. So take half of the universe and a different chronon sees
the other half. They meet. And they have a history of meeting. And that history of meeting is then the state
in our space-time." On "chronons become near in the history, a mechanism for locality".

## Searched first
- run 2133 (X2, reflection exchange): per tick the net is mean-field (each root has product ±1 with 112 of 240);
  no balance, no dimension plateau, light the shortest chain. Its code: sims/run2133/net.py, analyse.py.
  Check first whether it logged who met whom and when; if not, rerun X2 with a meeting log (cheap).
- Pauli: QUA-102 and MAT-007 (old map, open: why only unlike things meet; what two like bodies do),
  CRY-238 (our Pauli hunch: 2a not in E8, Cl(10) c†² = 0), CRY-162 (Cl(10) mode exclusion, a target spec).
- Published relatives: quantum graphity (Konopka, Markopoulou, Smolin, Severini: space condenses from a graph
  of who interacts); Van Raamsdonk 2010 (space-time from entanglement); causal sets (run 2133's brief).

## Tested
History H_ab = ticks at which a and b met. Weight w_ab(t) = Σ_{s∈H_ab} λ^{t−s} (try λ = 1, 0.9, 0.5) and the
distance d_ab = −ln w_ab, or the shortest chain through meetings of the last L ticks.
1. Locality: does the history graph cluster (chronons keeping one "half" meet again)? Repeat rate against
   the mean-field expectation.
2. Dimension: spectral dimension and Myrheim–Meyer of the history graph; does it plateau as N grows
   (16 to 1024 χ)? Run 2133's per-tick dimension did not.
3. Balance: embed χ by d_ab (classical MDS into 3 dimensions); is a body's set of last eight partners a
   spherical design (degree 1, 2, 3)?
4. Light: χ that go unmet for a while: longest chains in the history?
5. Pauli at the limit (by hand, to check): a root's product with itself is 2 and with its opposite −2, never
   ±1, so two χ in the SAME state (or opposite) never meet and never build a history: they cannot become near.
   Test: in the history embedding, is the distance between χ of equal state bounded below while unlike χ
   come arbitrarily close? Also whether like χ stay apart under every λ.

## Predictions
- The history graph clusters (repeat rate above mean-field) and its dimension settles where the per-tick
  dimension did not. Value of the dimension: not predicted with confidence.
- Pauli: equal-state χ have no shared history and keep a floor of distance (exact by the products above);
  whether the floor is one step of the history metric or larger is not predicted.
- Balance and light: no confident prediction; report plainly.

## How
Reuse run 2133's X2 rule; small first, time it, extrapolate; dashboard.html + progress.json live; one round;
lab notes: searched, tested, predicted (verbatim), results, slips, limits; label textbook / our reading / new.
