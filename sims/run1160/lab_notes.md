# Run 1160: matter's frame

Open since run 1154: why should matter mark only the ticks that
were there?

## By hand, before the run
 - The rule the boosted world needs (SwellingWorld.matter_rule), heat = (k/2)[B0^2/B - (eta - tau)],
   is (k/2B)[B0^2 - (eta^2 - tau^2)]: one over the budget times a function of the one number of
   the cell's pair of counts that a boost keeps.
 - One over the budget is what arrives in a step under the working pace: B things, each hopping
   with the chance 1/B^2. So that factor is not a separate rule; it is the count of arrivals.
 - At budget one, (1 - (eta^2 - tau^2))/2 = tau: paper one's "marks each arriving tick" and
   "marks each arrival with the chance k (B0^2 - (eta^2-tau^2))/2" are the same rule there.
 - "Marks every arriving tick" under the pace 1/B^2 is k tau/B^2 = (k/2B)[1 - (eta-tau)/B]; the
   needed rule is (k/2B)[1 - (eta-tau) B]. They differ only in the part with the field: how much
   the body's own field holds its marking back. (B0 = 1.)
 - Guess to prove: a heat that goes as the arrivals do under a boost (times e^-phi) and is paper
   one's at budget one is this rule and no other.

## Set-up
Run 1155's closed world of matter alone (1000 cells, five masses). There S = S0/B was put in.
Now the heat of each mass comes from a rule, solved together with the counts:
  rule I  (kept number):   S_i = K_i (1 - (eta_i^2 - tau_i^2)) / (2B)
  rule T  (arriving tick): S_i = K_i tau_i / B^2
K_i chosen so that S_i is run 1155's S0_i at budget 1.

## Predictions
 F1  In run 1155's world as it stands (S0/B put in), eta^2 - tau^2 at the five masses is the same
     at budgets 1, 2, 4 to better than 0.5%.
 F2  Rule I: S_i B is the same at budgets 1, 2, 4 to better than 0.5%, and B^3 grows evenly
     (slope over the first and last 500 of 3000 steps within 0.5%).
 F3  Rule T: S_i B rises from budget 1 to 4, by 3 to 8% for the masses (most for the heaviest),
     and the slope of B^3 rises by 1 to 5%.

## Results
 F1  HELD. eta^2 - tau^2 at the masses moves by 0.11 to 0.18% from budget 1 to 4. Not exact: the
     world of matter alone is not a boost.
 F2  HELD. Rule I: S B at budgets 2 and 4 within 1.4e-4 of budget 1; slope of B^3 changes -0.16%
     (run 1155's figure with S0/B put in: -0.16%).
 F3  PARTLY. Rule T: S B rises 2.3, 3.5, 4.8, 6.3, 7.6% (predicted 3 to 8%: the lightest is below).
     The slope of B^3 changes +0.65% within the run (predicted 1 to 5%: FAILED, too high a guess);
     it is 1.9 to 2.8% above rule I's throughout.
Lean: MatterFrame.lean, incl. matter_rule_unique (the rule is forced by: heat goes as the arrivals
do under every boost; paper one at budget one).
Limits: why the heat must go as the arrivals do is not shown. B0 is a number the rule needs. One
lattice, weak fields, the dust world as a state at each instant (run 1155's limits stand).
