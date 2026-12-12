# One set of labels (12 Dec 2026): what still uses the old labels

Tom (12 Dec): "At some point we need to throw out old labels. We need good labels, consistent, coherent labels in Python."
The one set is `physics.particles` (tested: `tests/test_particles.py`). Each root is a pair of SU(5) weights, `force`
(colour slots 0..2, weak slots 3..4) and `ring` (the tick's turning five). Name, Y, T3, Q and drift (= -6 Y) are computed
from those. It agrees with `labels.tick_frame_label` on every root.

Moved already: `physics.observer` (the family drift by copy is retired; bodies use particles).

Still on `labels.old_label` / `matter_roots` / `copy_of`. Each is to be ported or retired, and the change tells us what moves:
| Where | Uses | What rests on it |
|---|---|---|
| `membrane.light_state`'s test, runs 2299-2301 | the electron's four copies and the neutral Higgs_10_6 roots | the light-mass constant c^2 = 242/5 (`LIGHT_MASS_C2`) and the zero mode on copies 2, 4 |
| `vertices.py` | LABELLERS {"tick", "old"} | the vertex table in both readings (run 2280) |
| `chain.py` (4), `engine.py` (3), `info.py` (3) | old kinds and copies | to be read |
| `tests/test_paper.py` (8), `test_laws.py` (6), `test_established.py` (5) | old kinds in checks of the papers' numbers | the papers' tables |

First in line: the light state in the one set. Left-handed electrons are the L with T3 = -1/2 (ten pairs of places).
Their partners are e^c (five places). The vacuum is the neutral L, Lbar. A 10 x 5 table always leaves five left-handed
states without a partner. What the focus does with them is the question.
