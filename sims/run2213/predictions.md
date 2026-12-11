# Run 2213: predictions (written before any computation)

Question (via the measurement discussion): reduce the put-ins of run 2212's Born derivation (CRY-2026,
CRY-2027), one premise a run. This run: Z3, additivity over fine outcomes,
$$p_\Psi(A=k) = \sum_j p_\Psi(A=k,\ C=j).$$
Aim: show it follows if a probability is a share of the machine's counts (P1; EIN-003 a reading is a count of
meetings; QUA-096 a mark needs a meeting; QUA-035 the outside sees the sum over the inside).

Definition to be tested. A tape is the list of the meetings that made a mark in a whole number N of periods
(days of 30 ticks, or frames of 120), each meeting carrying one finest label $\omega\in\Omega$. For an event
$E\subseteq\Omega$,
$$p_N(E) = \frac{\#\{i : \ell_i \in E\}}{T_N},\qquad T_N = \#\{\text{marked meetings}\}.$$

## Predictions

- **Q1 (by hand, then exhaustive check).** $p_N$ is finitely additive on disjoint events and a coarse reading
  $g:\Omega\to K$ has $p_N^{g}(k)=\sum_{g(\omega)=k}p_N(\omega)$ exactly, for every tape, every N, every g. It is
  the cardinality of a disjoint union; nothing else is used. Expected to hold with no exception.
- **Q2 (computed exactly on the tower).** On the E8 tick (W^30 = 1), the tape of meeting values
  $\langle W^t a, b\rangle\in\{-2,\dots,2\}$ of a pair of roots is periodic with period 30, so
  $p_{N}=p_{1}$ for every N: no limit is needed; every share is a multiple of 1/30. I expect non-dyadic shares
  such as 1/3 and 2/3 to occur (CRY-1562: a quark meets the gluons on two ticks in three), unlike P3's amplitude
  weights (CRY-2027, dyadic only). I expect 1/4 NOT to occur as a share of one day (4 does not divide 30).
- **Q3 (by hand).** A periodic tape gives rational shares only. So the irrational Born weights the events reach
  (CRY-2027: 3/8 ± √2/4; the icosians' (3 ± √5)/8) are not the share of any periodic tape. Prediction: this is a
  real residue: "the share has a limit" on a non-periodic (growing) tape must be put in for them, and it sits
  on BOT-116/BOT-117 (a number not a fraction needs growth).
- **Q4 (computed exactly, the ties).** Ties in whole ticks (QUA-112/QUA-116): if each meeting is labelled once
  at the finest grain and ties are dropped AT THAT GRAIN, the coarse tally is the sum of fine tallies at every
  step s, so Z3 holds with ties. With M equal fine outcomes the coarse share is m/M exactly at every s. What broke
  in run 2212's table was the coarse race, whose ties are decided at the coarse grain: I expect, for M = 3,
  m = 1, equal per-tick firing q, the coarse race to give $(1-q)/(3-2q)\ne 1/3$ while the tally gives 1/3.
  Prediction about the residue: the tally depends on WHICH grain is finest: splitting one fine outcome into two
  finer ones changes which ticks are ties, so the share moves at first order in q. So the count is additive
  only relative to one fixed finest label (the mark itself). Expected to show up exactly.
- **Q5 (computed exactly, quantum side).** For Zurek's fine state $\Psi''$ (m/M up to M = 6): the A weight is the
  sum of the joint (A, C) weights (QUA-035's `shows_is_sum`, diagonal); the A weight is the same before and
  after C is read (projectors commute); and in $\Psi''$ the A label is a function of the C label on the
  support. Counterexample expected: a "C reading" that does not commute with A changes A's marginal, so the
  premise that the fine reading refines the coarse one has content.
- **Q6 (verdict, a reading).** Z3 is supplied for rational weights by the count, given: (i) one meeting, one
  mark, one finest label (the joint label (A, C) is in the mark; the A reading forgets C); (ii) a zero-weight
  label is never marked; (iii) for irrational weights, a limit of shares on a growing tape. I expect to call
  Z3 "supplied on whole periods, by counting", with (i) to (iii) as the residue, and (i) to be a sharpening of
  EIN-003/QUA-096 rather than a new premise.

What would count as a failure: any tape or g with $p^g\ne\sum p$ (would mean a slip in the definition); the
tick's day shares not periodic; the tie tally at the finest grain not equal to m/M with equal fine clocks.
