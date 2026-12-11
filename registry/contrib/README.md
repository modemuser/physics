# Contributed records

Records proposed from outside, waiting for review: one JSON object a line, in files named `<topic>.jsonl`, with the
schema of `registry/README.md`. Use placeholder ids (`CRY-NEW-1`, `DRAFT-...`) and check with
`python3 scripts/registry.py check --branch`. A record is moved into `registry/results/` with a final id by a separate
maintainer commit after a second read; it keeps a pointer to its contributed form.
