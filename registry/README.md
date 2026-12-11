# The registry

The index of the project: one record per result, premise, or open item in `registry/results/<rope>.jsonl` (one JSON object per line). `docs/MAP.md`, `docs/ESTABLISHED.md` (the named laws and the established results, with the papers underneath) and `docs/SPINE-INDEX.md` are generated from it.

```sh
python3 scripts/registry.py check        # ids unique, Lean names and runs exist, fields valid
python3 scripts/registry.py map          # writes docs/MAP.md, docs/MAP-old.md, docs/ESTABLISHED.md; site/crystal.html, site/one-map.html
python3 scripts/registry.py find words   # search the records
python3 scripts/registry.py next ROPE    # the next free id of a rope
python3 tools/claim.py CRY-531           # inspect one record and the commands to check it
```

## The ropes

| id | rope | what |
|---|---|---|
| CRY | crystal | the new map (clean crystal): the construction from E8, the tick, the modem, and space-time |
| BOT | bottom | early bits-and-ticks formalisation (top-down archive map) |
| STA | statics | gravity at rest (top-down archive map) |
| EIN | einstein | Einstein in time (top-down archive map) |
| QUA | quantum | quantum mechanics (top-down archive map) |
| WAL | wall | horizon, membrane, entropy (top-down archive map) |
| MAT | matter | matter, charge, the tower (top-down archive map) |
| COS | cosmology | cosmology (top-down archive map) |
| PRJ | project | tooling and cleanup |
| REB | rebase | bridges from the clean crystal to the old map |

## A record

| field | meaning |
|---|---|
| `id` | rope prefix and digits, e.g. `CRY-531`, `BOT-088`. Never reused. |
| `rope` | one of the rope names above |
| `rung` | group within the rope (for `crystal`, usually the `short` title of its spine section) |
| `section` | spine section key (`registry/headlines.json`), or `"none"` when not yet in a spine section (`cluster` names the topic) |
| `also_in_sections` | optional list of additional spine section keys |
| `direction` | derivation direction: `"bottom-up"` (from the construction without the target put in), `"top-down"` (target law put in and checked), or `"mixed"` (uses both or an established input) |
| `title` | short summary title |
| `statement` | concise mathematical or physical statement |
| `kind` | `"result"`, `"premise"`, `"debt"`, `"question"`, `"lead"`, or `"inconsistency"` |
| `status` | `"proven"` (Lean), `"computed"` (run), `"by-hand"`, `"adopted"`, `"put-in"`, `"open"`, `"parked"`, `"failed"`, `"withdrawn"`, or `"settled"` |
| `date` | date the record reached this status (`YYYY-MM-DD`) |
| `lean` | list of `<Library>/<Folder>/<File>.<theorem>` (or `<Library>/<Folder>/<File>` for a whole file), **relative to the repository root** (e.g. `Physics/SpaceTime/FourNullLinks.det_G`, `Reached/...`, `Mixed/...`, `TopDown/...`) |
| `target_lean` | list of Lean target references relative to the repository root (when `status` is not yet `proven`) |
| `runs` | list of simulation run numbers (`sims/runNNNN/`) |
| `rests` | premise names from `docs/PREMISES.md` |
| `open` | what is not shown (empty if nothing) |
| `open_class` | for a proven record with an `open` note: `"limit"`, `"lead"`, `"by-hand"`, `"assumption"`, `"scope"`, or `"stale"` |
| `open_covered` | record id that counts the assumption or by-hand step |
| `weight` | for open/parked/settled/withdrawn records: `"debt"` (something rests on it) or `"question"` |
| `importance` | optional editorial weight on result records: `"major"` or `"minor"` |
| `origin` | required for `put-in` and `adopted` records: `"ours"`, `"established"`, `"named"`, or `"housekeeping"` |
| `origin_note` | short explanation of where the input comes from |
| `sort` | classification of a `put-in`/`adopted` record (`"extra"`, `"definition"`, `"reading"`, `"borrowed"`, `"tower"`, `"net"`, `"premise"`, `"project"`, `"duplicate"`) |
| `corrected_by` | list of record ids that correct this record |
| `corrects` | back-link list of record ids that this record corrects |
| `superseded` | `true` or correcting record id when superseded |
| `see` | ids of related records |
| `name`, `part_of` | named physical law (`Dirac`, `Schwarzschild`, ...) and earned sub-parts |
| `target_hit` | published result reached (`source`, `match`, `adds`, `checked` in `{"abstract", "paper"}`) |
| `case` | `true` when the record is a worked case on one set-up |

## Established results and headlines

- `registry/headlines.json`: the spine sections (`HL-01`..), their `key`, `short`, `title`, `says`, `standing`, `open`, `records`, `parts`, `putins`, `names`, and `established` (the established results a section lists).
- `registry/established.json`: the established results, published or measured results listed before they are tested (`H-001`..; drawn on the map as diamonds), their `tier`, `source`, `statement`, `state`, `records`, and `runs`.
- `registry/variables.json`: named numerical settings and whether each is put in, counted, or proven.
