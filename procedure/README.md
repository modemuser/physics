# procedure/

The method's firm rules as data. `rules.toml` holds each rule with its number, a one-line statement and what holds it:
the checks that enforce it (`path::function`, run by `physics.tests.run_all` or `tools/check.sh`, as its `runs_in`
says), or `discipline` with the reason no code holds it yet and what code could. It also holds the four lines every
brief opens with and the line on a failed prediction.

How the pieces fit:

- **The rules and their checks.** `src/python/physics/tests/test_procedure.py` reads `rules.toml`: every rule has a
  statement and a holder, every named check exists and runs where the rule says. A rule held by two different checks
  is split (`18a`, `18b`). A rule that moves from discipline to code gets its check first, then its `held_by`.
- **The steps that were remembered and then forgotten** became tools: `tools/commit.py` (no signature, the author of
  `CITATION.cff`, the lab notes of a run complete, the targets watch after a package commit), `tools/brief.py` (the
  four lines first, the search run twice with different words and shown, the rules, the failed-prediction line, then
  the task) and `tools/procedure.py` (the readings they share; `python tools/procedure.py` prints the rules and their
  holders, `--lab-notes` checks every run's notes).
- **The private list.** The working list of firm rules is kept privately, with the wording and the reasons as they
  were said. When it is on the machine (located by `<home>/.config/physics/procedure.toml` or `PROCEDURE_MD`),
  `test_procedure` checks that `rules.toml` has as many rules, in the same order, and the same four lines; elsewhere
  that test is skipped.
- **The reminder.** A private session hook asks, at each message, for one firm rule by its number only, rotating
  through the list, and points to the list for the answer. It counts the rules the same way `test_procedure` does,
  so a rule added to one list and not the other shows at once.
