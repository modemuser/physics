# Run 1760: does exchanging two alike walkers give a sign from the walk's structure?

## Searched first
- `registry.py find spin statistics exchange`: 33 records. Relevant: CRY-163 (open; shape from top-down target archive, spin-statistics
  by BHW parity on Wightman kernels, E12 2pi sign -- not on the tower's walkers), CRY-279 (exchange sign in part: discrete pair sign
  from E8's Chevalley cocycle, not space-time Fermi statistics), CRY-162 (Cl(10) CAR, a target on hand-written objects).
  QUA-102 (open outline: "does a swap of two such bodies give a sign?"), QUA-103 (parked: spin and swap sign one thing?).
- `Physics/SpaceTime/PauliOnTheSixteen.lean`: only a mode a with a^2 = 0; its own header says two walkers / exchange not shown.
- `Physics/SpaceTime/SpinHalfDoubleCoverOnTheLinks.lean`: Fx(pi) = -1, Fx(2pi) = 1, Fx(alpha) turns Ly,Lz by 2 alpha. Used here.
- No file ExchangeSignOfTwoWalkers existed; sims/run1760 did not exist.

## Tested, and why
Exchange of two walkers with frames, built from the walk's own half-turn R_a = Fa(pi/2) = -La (spinor half-turn, hop angle pi/2):
E_a = SWAP (R_a (x) R_a) on C^4 (x) C^4. Which two-walker states are fixed by E_a for all a, and what is their swap parity?
Control: spin-1 (3x3 rotations by pi).

## Predictions (before computing)
1. E_a^2 = +1 (since R_a^2 = -1 on each, product +1), eigenvalues +-1.
2. Since L_x L_y = L_z: E_x E_y = L_z (x) L_z, and E_x E_y E_z = SWAP. So the joint sign (sx,sy,sz) fixes the swap parity = sx sy sz.
3. Hence a state with E_a psi = s psi for all a has SWAP psi = s psi. So "fixed by all three" (s=+1) would be SYMMETRIC, not antisymmetric;
   the antisymmetric set is the s=-1 eigenspace. I expect BOTH to be non-empty for the 4-number walker (it is spin-1/2 (x) a 2-fold multiplicity),
   so the walk does not single out antisymmetry. Predicted dims: s=+1: 1 (symmetric), s=-1: 3 (antisymmetric).
4. Spin-1 control: s=+1 dim 3 (symmetric), s=-1 dim 0. Pure spin-1/2 (2 numbers): s=-1 only (singlet), dim 1; s=+1 dim 0.

## Results (run.py, exact matrices of ThirdsOnLinks)
- Walker (4 numbers): E_a^2 = 1 (all a); E_a commute; E_x E_y E_z = SWAP exactly. E_a eigenvalue counts +1:6, -1:10.
  Joint signs (sx,sy,sz): (+,+,+) dim 1, SWAP=+1; (-,-,-) dim 3, SWAP=-1; others have SWAP = sx sy sz.
- Pure spin-1/2 (2 numbers, R = -i sigma): only (-,-,-) exists among all-equal signs, dim 1, antisymmetric (the singlet).
- Spin-1 (3x3 pi-rotations): (+,+,+) dim 3 symmetric; (-,-,-) absent.
- All predictions (1 to 4) held, including dims 1 and 3. No failed predictions.
- Structure: E_a = 1 on psi means psi = matrix J with L_a J L_a^T = J, i.e. J commutes with all L_a: J in the right-multiplication algebra
  (1, Rx, Ry, Rz). J symmetric: J = 1 (sym, dim 1). J antisymmetric: span(Rx,Ry,Rz) (dim 3). The walker's four numbers = spin-1/2 (left) x a 2-fold
  right multiplicity; the swap parity is (spin singlet: -1) x (parity in the right-multiplicity factor).

## Lean
Physics/SpaceTime/ExchangeSignOfTwoWalkers.lean, built (`lake build Physics.Attach.ExchangeSignOfTwoWalkers`, ok): E_sq, E_comm, E_prod (ExEyEz = swap),
swap_parity_of_fixed, symmetric_of_fixed_plus, antisymmetric_of_fixed_minus, exchange_sign_not_forced (both exist, with explicit witnesses).

## Verdict / limits
The sign does NOT fall out. The -1 of a 2pi frame turn (Fx(pi) = -1) cancels between the two walkers in E_a = SWAP (R(x)R). The exchange
eigenvalue is s with swap parity s; both s = +1 (sym) and s = -1 (antisym) occur on the walker. For a spin-1/2 alone the rotation-invariant two-body
state is antisymmetric and for spin-1 symmetric (the (-1)^{2j} rule), but the walker carries a multiplicity factor that can compensate, so the
walk does not fix it. Extra input that would: (a) belt/Berry-Robbins: the exchange is the 2pi turn of ONE frame relative to the other (R(2pi)(x)1 = -1 on
each walker), i.e. postulate E psi = -psi... no: postulate that a physical exchange equals the loop in configuration space with frames, so psi picks -1 per
relative 2pi; (b) restricting the walker to the spin-1/2 factor (no right multiplicity), i.e. fixing the right-multiplication label as not part of "alike".
Neither is shown. Not Pauli, not spin-statistics.
