# Brief for the book catch-up writers (13 Dec)

The book (paper/book.tex, one file per section under paper/book/<chapter>/) is the text we keep; the article, letter and
note are amended from it later (not by you). Your job: bring your book files up to date with the records listed for
them in notes/book-catchup-2026-12-13.md, written into the section in its own cadence, as a physics book, not as a log.

Read first: your files whole; one neighbouring file for voice; the records themselves in
registry/results/crystal.jsonl (title, statement, status, open) and, where a number or reason is unclear, the run's
sims/runNNNN/lab_notes.md. The inventory's one-line claims are trimmed titles: always read the record.

How to write:
- "We" voice, standard nomenclature, plain sentences with the equations beside them (LaTeX, display where it helps).
- Say what each claim is: proven in Lean, computed exactly, computed in digits, a reading, or put in. Never upgrade a
  status. A put-in is named as one. Mark claims with \mk{...} pointers in the form your file already uses
  (e.g. \mk{C CRY-NEW-175}, \mk{L CRY-1925}).
- Failed and withdrawn records: state briefly what was tried and why it was withdrawn, where it teaches something; do
  not present them as results. Where a later record supersedes an earlier one, state the later one.
- Fold related records into one paragraph; do not write one paragraph per record. Place new material where it belongs
  in the section's argument, not appended at the end. Keep what is there unless a record corrects it.
- Names in the papers: the tick ℵ (\aleph), the day ℸ = 30 (\daleth), the body ℶ = 4ℸ = 120 (\beth), four frames; a
  frame is what a day leaves (one holon ρ); the hour is a word, written ℸ/3, no symbol. χ is a chronon. Say the modem,
  modulation, demodulation, projection.
- Never in the papers: the words listed in tools/check_forbidden.py; any person's name for the researchers; quotes of anyone; names of AI tools; file paths outside the repo. Measured values may be cited as targets.
  researchers; quotes of anyone; names of AI tools; file paths outside the repo. Measured values may be cited as targets.
- If a file is marked \fromspine and you rewrite it through, delete the mark.

Checks before you report: run `python3 tools/check_forbidden.py | grep FORBIDDEN | grep paper/book` (nothing from your
files); compile in your own copy so writers do not collide: `d=$(mktemp -d); cp -R paper "$d/"; cd "$d/paper" &&
tectonic book.tex` and fix any error you introduced. Do not run git commands that change state, do not edit any file
outside your list, do not commit.

Report in under 20 lines: per file, how many records you wrote in and how (which paragraphs), records you left out and
why, anything in the records that contradicts the book's existing text (say which is right, with the record ids).
