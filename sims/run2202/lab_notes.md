# Run 2202: two states per orbital state as two chronons meeting (9 Dec)

Run 2199 (CRY-2000 to CRY-2002) got Madelung's
order from the Thomas-Fermi atom with one put-in on the construction side: two states per orbital state.

Files: `predictions.md` (before computing), `run.py` (sympy, exact; 5 s, 66 MB), `out.txt` (46 checks, all PASS).

## Searched first
`registry.py find exclusion pauli` (95 records hold half), `find spin statistics exchange sign half turn`;
`seen.py exclusion two states`. Read: MAT-007, QUA-102, QUA-096, QUA-103, CRY-162, CRY-426, CRY-766, CRY-171,
CRY-1996, CRY-2000..2002, and the two nearest earlier results:
- **CRY-772** (Lean, run 1760): exchange E_a = SWAP (R_a (x) R_a) with the walk's own half turn; both signs occur on the
  walker; the 2 pi sign cancels between the two walkers; the second factor of two (right multiplications) compensates.
  "Not Pauli, not spin-statistics." Run 1760 named what would force it: exchange as the 2 pi turn of ONE frame against
  the other (belt / Berry-Robbins), "not shown".
- **CRY-785** (Lean): with the same value of the second factor, the pair is the spin singlet, sign -1.
- `TopDown/Rule/SquaresForced` (P3: the event is sum and difference with halves) and `TopDown/Rule/NoMeetingOfThree` (no whole event
  of three).
No record has the event of two applied to two chronons as the symmetric/antisymmetric split, the Hopf angle of the
difference channel, or the rigid half turn that carries one chronon onto the other.

## Notation
chi = a + b i + c j + d k, U(chi) = [[z1, -conj z2], [z2, conj z1]], z1 = a + i b, z2 = c - i d. Spinor = first column;
left multiplication turns the spin frame, right multiplication is the second factor; h(chi) = chi i conj(chi) is the
spin axis (Hopf). Event of two $E(a,b) = \big(\tfrac{a+b}{\sqrt2}, \tfrac{a-b}{\sqrt2}\big)$. Relative turns
$\xi = \chi_1\bar\chi_2$ (CRY-1996), $\eta = \bar\chi_1\chi_2$; $\mathrm{Re}\,\xi = \mathrm{Re}\,\eta = \langle\chi_1,\chi_2\rangle$.
O = the pairs with $\langle\chi_1,\chi_2\rangle = 0$ (the relative turn is a half turn).

## Results

### (1) The two channels (computed exactly; by hand standard)
- Event of two on $a = \psi\otimes\phi$, $b = \mathrm{SWAP}\,a$: sum = symmetric part, difference = antisymmetric part.
  The entries of $\sqrt2\,D$ are the 2x2 minors $\psi_i\phi_j - \psi_j\phi_i$: **the difference channel is empty iff the
  two one-chronon states are parallel** (rank 0 or 2).
- Same orbital, spinors $s_1, s_2$ of two chronons: $D = (o\otimes o)\otimes\det[s_1\,s_2]\,|{\rm singlet}\rangle$ and
  $$|D|^2 = 1 - |\langle s_1,s_2\rangle|^2 = \tfrac{1 - h_1\cdot h_2}{2} = \sin^2\tfrac{\Theta}{2},\qquad |S|^2 = 1+\cos^2\tfrac{\Theta}{2},$$
  $\Theta$ the angle between the two Hopf images (Lagrange's identity and the Hopf identity, both symbolic).
  Same spin (same Hopf point, any fibre phase): empty. Opposite spin ($\chi_2 = \chi_1 j$, $h(\chi_1 j) = -h(\chi_1)$): full.
- Occupation (exact, by permutation orbits): the space in the difference channel of every pair of $k$ chronons has
  dimension $\binom{d}{k}$ for $d = 2, 4, 6$ (checked to $k = 4$); for one orbital ($d = 2$): **1, 2, 1, 0 for k = 0..3**.
  By hand for all d, k: a repeated label puts a transposition in the stabiliser, which forces the coefficient to be
  minus itself. Per subshell $2(2l+1)$, per level $\sum_{l<n}2(2l+1) = 2n^2$ (symbolic).
- **"Unlike" (MAT-007).** The statement "only unlike things meet [in the difference channel]" and "the difference
  channel vanishes on parallel states" are one statement when "unlike" means *not the same one-chronon state*. Inside
  one orbital state the only label left is spin, so there unlike = differing spin, with weight $\sin^2(\Theta/2)$, full
  for opposite spin. "Going different ways on a link" is an orbital label (a different orbital state: they then meet
  without needing opposite spin). "Different tables" (if a table is a further label) makes the two not alike at all.
  So the spin reading is the one that gives two per orbital state; the other two are other labels, not rivals.

### (2) The 2 pi sign (computed exactly; the statistics is a reading)
- $D^j(-\chi) = (-1)^{2j}D^j(\chi)$ (j = 1/2..2, unitary, homomorphic); $h(-\chi) = h(\chi)$, $h(\chi e^{i\varphi}) = h(\chi)$:
  the Hopf square (spin 1, light-like) does not see the 2 pi turn.
- **Kinematic identity (by hand, checked symbolically):** a half turn $m$ is a pure unit, $m^2 = -1$. If a rigid half
  turn of the pair carries $\chi_1$ onto $\chi_2$ it carries $\chi_2$ onto $-\chi_1$:
  $$(\chi_1,\chi_2)\ \xrightarrow{\ e^{-n\pi/2}\ }\ (\chi_2,\,-\chi_1),\qquad n = \xi .$$
  It exists iff $m = \chi_2\bar\chi_1$ is pure, i.e. iff $\langle\chi_1,\chi_2\rangle = 0$; its axis is the relative turn.
  So on O the rigid half turn is the swap times the 2 pi turn of one chronon; on amplitudes of degree 2j in each frame
  it is $(-1)^{2j}\,\mathrm{SWAP}$.
- On O the label-plane rotation $(\cos t\,\chi_1 + \sin t\,\chi_2,\ -\sin t\,\chi_1 + \cos t\,\chi_2)$ is the common turn
  $e^{-nt}$ of both; off O it leaves the unit chronons: $|\cos t\,\chi_1+\sin t\,\chi_2|^2 = 1 + \sin 2t\,\langle\chi_1,\chi_2\rangle$.
- **The event of two keeps two chronons iff they are orthogonal:** $|(\chi_1\pm\chi_2)/\sqrt2|^2 = 1\pm\langle\chi_1,\chi_2\rangle$.
  On O the outputs are $e^{\mp n\pi/4}\chi_1$, two opposite quarter turns of the first. Like chronons ($\chi_2 = \chi_1$):
  difference empty; $\chi_2 = -\chi_1$: sum empty.
- Exchange sends $\xi\mapsto\bar\xi$; the 2 pi turn of one sends $\xi\mapsto-\xi$; they agree exactly on O.
  $D^j(n)^\dagger = (-1)^{2j}D^j(n)$ for a half turn n (j = 1/2, 1, 3/2).
- **Invariant amplitudes and run 1760's compensation.** Amplitudes invariant under common turns of bidegree (2j, 2j) are
  the $(2j+1)^2$ harmonics of degree 2j in $\eta$ (computed, N = 2j = 1..4). The swap acts as $(\eta_4,\vec\eta)\mapsto
  (\eta_4,-\vec\eta)$, i.e. as $(-1)^l$; swap-even/odd dimensions 1/3, 6/3, 6/10, 15/10. **Every amplitude with the
  wrong sign, $-(-1)^{2j}$, vanishes on O** (it carries an odd power of $\eta_4 = \langle\chi_1,\chi_2\rangle$). For
  j = 1/2 the one swap-even invariant is $\tfrac12\mathrm{tr}\,D(\eta) = \langle\chi_1,\chi_2\rangle$ itself: run 1760's
  symmetric state is the overlap of the two chronons, zero exactly where the event of two returns two chronons.
- Side (P12): the same split is hydrogen's level n = 2j + 1 in CRY-1996's picture: exchanging the two chronons of a
  level acts on its $n^2$ states as $(-1)^l$, orbital parity.
- **Spin and statistics: a reading.** If the exchange of two like chronons is read as the rigid half turn that carries
  one onto the other (the Finkelstein-Rubinstein / Berry-Robbins 1997 line, Feynman's belt; **from memory, not opened**),
  then the pair picks up $(-1)^{2j}$: -1 for a chronon, +1 for its Hopf square, and spin and statistics are both
  $m^2 = -1$. Put in: that identification, and that the amplitude is single-valued under it (or that the pair sits on O).

### (3) A third chronon (computed exactly)
- One orbital, two-valued spin: the common difference channel of (12), (23), (13) on $(\mathbb C^2)^{\otimes3}$ is {0};
  symbolically, $s_1, s_2, (u s_1 + v s_2)$ antisymmetrised is 0: a third spinor is always a combination of the two
  present.
- The pair's difference channel is the singlet: $S^2 = 0$, SWAP = -1, dimension 1, and all three run-1760 exchanges
  $E_a = \mathrm{SWAP}(U_a\otimes U_a)$ give -1 on it.
- P3's "no meeting of three" (NoMeetingOfThree: no whole $3\times3$ event) and $\Lambda^3\mathbb C^2 = 0$ are different
  facts; no identity found between them. A resonance only.

## Predictions: held and failed
P1-P10, P12-P15 held as stated. P11 is a reading, as predicted. **Missed in part (P8 against P4):** "the event of two
keeps two chronons" (orthogonal in $\mathbb R^4$, O) and "unlike in spin" (orthogonal in $\mathbb C^2$) are not the same
condition. Opposite spin ($\chi_2 = \chi_1 j$) lies on O, but so does same spin with a quarter fibre phase
($\chi_2 = \chi_1 i$, $\langle\chi_1,\chi_2\rangle = \cos\varphi$, zero at $\varphi = \pm\pi/2$), whose spin difference
channel is empty. So the chronon-level meeting (O) and the state-level exclusion (difference channel) are two levels of
one picture, not one statement. Not expected before the run.

## Slips
- First run: the quaternion encoding had k = -(ij) (z2 = c + i d), so the check $ijk = -1$ failed; fixed to z2 = c - i d.
  All other tests are general in the symbols, so only that check changed.
- First run: the spin-j matrices were normalised the wrong way (divided by $\sqrt{\binom{2j}{m}}$ instead of multiplied),
  not unitary for j >= 1; P5 and P9 failed at j >= 1; fixed; all pass.
- A structural `==` on sympy matrices gave False for an antisymmetry that expands to zero; replaced by expand.

## Limits
- Exclusion is not derived. Shown: the event of two on the pair of orderings *is* the sym/antisym split (by
  construction), and in its difference channel like chronons are empty and one orbital holds 0, 1, 2. Why matter is
  in the difference channel rests on the reading in (2), with run 1760's compensating states removed only on O, not in
  general. Off O the swap-even spin-1/2 amplitude (the overlap) exists.
- The two-valued spin is the chronon's spinor; that a chronon in an orbital carries exactly this C^2 is the reading of
  CRY-1996 and the quaternion premise, not derived here. "Same orbital" is taken from standard physics (run 2199).
- Lean: none. A small Lean file could hold the kinematic identity ($m^2 = -1$ gives $(\chi_2,-\chi_1)$, existence iff
  $\langle\chi_1,\chi_2\rangle = 0$), the norm of the event of two, and $\Lambda^3\mathbb C^2 = 0$.

## NEW relative to
- CRY-772 / run 1760: there exchange = SWAP$(R\otimes R)$ (common half turn about a fixed axis) and the sign cancels.
  NEW: the half turn about the *relative* turn's axis carries one chronon onto the other and the other onto minus the
  first; this exists exactly on O; there the swap equals the 2 pi turn of one, and run 1760's compensating
  (wrong-sign) invariant amplitudes all vanish on O (for j = 1/2 the compensating one is the overlap $\langle\chi_1,\chi_2\rangle$).
- CRY-785: there sign -1 needs equal second factors. NEW: a different route to -1 (orthogonal chronons), no assumption
  on the second factor, but an assumption on where the pair sits (O) or on what an exchange is.
- CRY-162 / CRY-426 (CAR on hand-written operators): NEW: the occupation 0, 1, 2 and $2(2l+1)$, $2n^2$ from the
  difference channel of P3's event, with the Hopf weight $\sin^2(\Theta/2)$.
- CRY-1996: NEW side fact: exchanging the two chronons of a hydrogen level acts as $(-1)^l$.
- MAT-007, QUA-102, QUA-103: partial answers (see records); QUA-102's "does a swap give a sign" answered only under the reading.
