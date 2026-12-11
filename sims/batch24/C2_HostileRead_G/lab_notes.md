# C2: Hostile Read of Part G and Strict-Split Audit

- **Tested:** Automated audit (`audit_split.py`) across all `37` Batch 24 notes (`notes/batch24/[LFNQGAC]*.md`) and all `21` Batch 24 Lean modules (`Physics/Attach/Batch24/*.lean`), checking strict-split line-1 headers, hostile-reader footers, zero observer interval words in `FourRenderings.lean` and Machine-side notes, zero `E12` imports/mentions in Machine-side work, zero bare ASCII `chi` in prose, and explicit reading labels on every `G` section/table.
- **Predictions:** Once false-positive comments/LaTeX `\chi` and negation disclaimers are handled cleanly, `note_issues = 0`, `lean_issues = 0`, and all `37` notes and `21` Lean files pass.
- **Results (verified):** `notes_checked=37, note_issues=0, lean_checked=21, lean_issues=0`.
- **Slips & limits:** Automated check verifies syntactic separation; `C1` and `C2` notes record the semantic referee findings.
