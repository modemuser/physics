# Run 1755: cheap re-bases (Lean only, no numerics)

**Searched first.** `registry.py find CRY-066 068 078 097 098 161 168 100`; read `notes/strategy-ledger-2026-12-01.md`
(cheap re-bases, semiclassical set) and `notes/map-audit-2026-12-01-night.md` sections 3 and 7.3; the old theorems
(`Physics/SpaceTime/WebBoostAndDwell`, `Reached/Z2GaugeLoops`, `Reached/ThermodynamicsAndBoltzmann`, `Reached/TargetsAttachSecond`);
the tower objects (`Physics/SpaceTime/BellOnThePair`, `CombinedTick`, `FourNullLinks`, `Ten`).

**Tried.** One new file `Reached/CheapRebases.lean` (name free; run folder free). Built with
`lake build Physics.Attach.CheapRebases` (about 25 s; the Targets oleans were present). Axioms of the seven headline
theorems (`axioms_check.lean`): propext, Classical.choice, Quot.sound only.

**Slips.** (1) `Matrix.mul_kronecker_mul` has to be rewritten right to left. (2) `e8TreeAdj_symm` in `Reached/Z2GaugeLoops`
is private: re-proved as `e8Adj_symm` (the quotient types agree by proof irrelevance). (3) A first draft of the
proper-time statement had a placeholder conjunct and a `sorry`: replaced before the build.

**Not written (and why).** CRY-066: no finite state set with a tick permutation and a bath on the tower.
CRY-168: leading term of the walk law's defect needs a sixth-order cosine remainder. See the note.

**Limits.** Not added to `Physics.lean`; no registry, no premises changes.
