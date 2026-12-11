# L6: Whose Latch (Machine side, E8 only)

- **Searched first:** `run 1908`, `run 1909`.
- **Tested:** (a) One fixed latch `{α₁, α₂}` for every `χ` (`0` per-χ choices); (b) per-χ latch `{χ, β}` with `⟨χ, β⟩ = 0` (`126` roots, `63` pairs `±β` per `χ`), testing whether `W` singles out a unique pair `±β` by `max |f(β)|`, `max |⟨W χ, β⟩|`, `(max |⟨W χ, β⟩|, max |f(β)|)`, or `W`-ring membership.
- **Predictions (before running):**
  1. Every `χ` has `126` perpendicular roots (`63` pairs).
  2. No tower-based rule singles out a unique pair `±β` for all `240` `χ` without ties.
- **Results:** Both held: `126` (`63` pairs) for all `240` `χ`; `max |f(β)|` leaves `2..10` roots tied (unique pair for only `30` of `240` `χ`); `max |⟨W χ, β⟩|` leaves `2, 54`, or `126` tied (unique pair for `102` of `240`); combining both leaves `2..10` tied (unique pair for `172` of `240`, failing on `68` `χ`); same `W`-ring holds `0..14` perpendicular roots.
- **Slips & limits:** Only natural `W`-based tie-breakers tested; the structure supports one fixed diagram latch `E2`, not a per-χ perpendicular partner.
