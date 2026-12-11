# Run 1743: the mass meeting over the reals, in Lean (`Physics/Matter/RealMeeting.lean`)

1 Dec 2026. Lean; numerics first in `check.py` (output `check.out`). Nothing in registry/, MAP, map.html, the working rules, PREMISES.md edited; no git; nothing published; file not added to Physics.lean. `sims/run1743/` and `RealMeeting.lean` were free (ls).

## Searched first
`registry.py find mass meeting` (600 records; BOT-092 and the old mass-law records), `find cos m cos phi` (610; BOT-133, BOT-319 only partial matches). No record of a real-K statement. Read: lab notes 1741, `MeetingGivesMass.lean`, `RightHandIsBackward.lean` (V*, V_R, T1, backward_Vs_one), headers of `CombinedTick`. Not found here is not absent.

## Tested (numbers, 20 random angle triples with c_a^2 + s_a^2 = 1, random m, a, b; Lean conventions)
K^2 = -1, K^T = -K, X^2 = 1, K = XZ, XK + KX = 0 exactly (0.0); U orthogonal, K U = U^T K, X U = U^T X (4e-16); W = (cos m - sin m K) U orthogonal (7e-16); W + W^T = cos m (U + U^T) (2e-16); (aX + bK)^2 = a^2 - b^2 (2e-15); sorted eigen cos(omega) of W = cos m times the eigenvalues of (U+U^T)/2 (1e-15).

## Predicted (coordinator): items 1 to 3 go through. They did, first try for 1 and 2; 3 needed only simp with fromBlocks.

## Proven (build passes: `lake build Physics.Storeys.RealMeeting`)
real_meeting (any ring, algebra over a commutative ring), K_U' (K U' = U K derived from K K = -1 and K U = U' K alone), real_meeting_orth, pairK_sq, pairK_transpose, pairK_inverts, pairK_eq_XZ, X_K_anticomm, pairX_inverts, pair_real_meeting, tower_real_meeting (n = 1 as c_a^2 + s_a^2 = 1 each), quad_sq, real_eigen_shell, tower_real_shell.

## Slips
First K_U' draft used U U' = 1 needlessly; the derivation needs only K^2 = -1 and K U = U' K. Two simp lemmas misnamed (Matrix.mul_eq_one_comm is the root mul_eq_one_comm). Header once contained the word "sorry" and tripped the grep; reworded.

## Limits
Uniqueness of K up to sign (nullspace of dimension 2, run 1741) not proven; the eigenvalue bridge is the forward reading on a given common eigenvector (the converse needs a common eigenbasis, not built); unused-variable linter warnings remain (h2 in pairK_inverts, hW1 in real_eigen_shell); T1, the pair and m stay put in as in MeetingGivesMass.
