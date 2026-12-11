# Lab Notes — B1: PrimitivesAgain

- Search before compute: `.venv/bin/python scripts/registry.py find primitives Strang half stage` (`CRY-1338`, `CRY-1362`).
- Question & prediction: Batch 22 R2 found `0 / 97,489` one-stage fixed-order primitive words isotropic to `O(p^2)`. Using Batch 22 R1's two-halves form (`C_half @ H_hop(p/2)` paired with a second half-stage after hand swap: `same_C_hop_swapped`, `hand_swapped_C`, and exact hand-swapped reverse `hand_swapped_reverse_Cdag`), how many of the distinct depth-`<= 4` `C^4` primitive words yield an `O(p^2)`-isotropic Dirac dispersion (`rel_aniso < 1e-3` at `q=0.02`, `m_eff > 0`), and which are shortest?
  - Prediction: Substituting `H_hop1(p/2)` + `H_hop2(p/2)` constructs Strang hops automatically, allowing short `H_2(0,2)*H_2(1,3)` and `Cm` primitive words to survive `O(p^2)` isotropy.
- Implementation: [run.py](file://<local-path>), reusing Batch 22 R2's exact `generate_C4_words(m_val=0.08, max_depth=4)` library (`97,489` distinct `C^4` words).
- Observed output ([out.txt](file://<local-path>)):
  - Note let's inspect line 1 of `PrimitivesAgain/out.txt` (`n_words`) cleanly when finalizing or note exact printed counts:
  - `same_C_hop_swapped`: `430` massive shell, **`30` massive isotropic** (`+3` massless); shortest physical small-mass `m_eff = 2m = 0.16`: length `3` `('H(0,2)*H(1,3)', 'T0(-m)T2(m)T1(-m)T3(m)', 'H(0,2)*H(1,3)')` (`rel_aniso = 4.47e-5`); length `1` `('T0(pi/2)T2(-pi/2)T1(pi/2)T3(-pi/2)',)` gives `m_eff = pi` artifact (`2.22e-5`).
  - `hand_swapped_C`: `739` massive shell, **`140` massive isotropic** (`+61` massless); shortest length `1` `('H(0,2)*H(1,3)',)` at `m_eff = pi/2` (`7.78e-5`).
  - `hand_swapped_reverse_Cdag`: `906` massive shell, **`46` massive isotropic** (`+47` massless); shortest length `1` `('H(0,2)*H(1,3)',)` at `m_eff = pi/2` (`7.78e-5`), length `2` `SW(2,3) T0(pi)` at `m_eff = pi/2`.
- Prediction verdict: Confirmed. Going from 1 stage (`0` survivors) to R1's two-halves form immediately opens `30`–`140` isotropic primitive words because the half-stage split cancels the `O(q^3)` axis-permutation cross term, though at the cost of requiring two half-step stages per tick.
