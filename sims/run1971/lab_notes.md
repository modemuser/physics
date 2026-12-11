# Run 1971: the first atom's states, sorted and exported for the modem page (7 Dec 2026)

**Asked:** a 3 + 1 view on the modem page.

**Searched first.** CRY-1569 (run 1933: hydrogen's shells on the net: levels, multiplicities, cubic labels), CRY-1631 (run 1964: the driven atom, the dipole rule), CRY-1246. Not on file: the states themselves.

**Tested.** Run 1933's atom imported unchanged (box 64, Bohr radius 4 links, m = π/4); the 14 lowest states; inside each level the common eigenvectors of the net's three mirrors (and of the swap of x and y).

**Predicted and found.** P1 held (levels equal to 3e-16). P2 held: signs give 1; 1 + 3; 3 + 3 + 3. P3 held: ⟨2p_z|z|1s⟩ = 0.412 a_B, ⟨2s|z|1s⟩ = 1.9e-4 links (I wrote 'to 1e-10': the 2s and the 1s are not exact mirror partners in z, they are both even; the small number is the quantisation of the eigenvectors, not a symmetry: a slip in the prediction's reason), ⟨2p_x|z|1s⟩ = 0 to 1e-14. P4 FAILED: within 16 links only 0.457 of a 2p and 0.329 of the 2s; the second shell's mean radius is 17.6 and 20.4 links against 3.61 for the 1s. Second pass with 32 links: 1.000, 0.961, 0.896. P5 held: period 159.6 steps.

**Limits.** Digits. The third shell is box-limited at 64 (its levels here are not near 1/9; run 1933 needed 192). For the page only the first two shells are exported, on every second place within 32 links. That a mix's swing is the frequency of the light shed (CRY-1705) is a reading.

**Files.** `run.py`, `out.txt`, `atom.json` (the export), `predictions.md`.
