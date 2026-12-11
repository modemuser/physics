"""run1372, second step: read sims/run1372/results.json and write the readable file and the hand-back JSON.
Run from the repo root after run.py: .venv/bin/python sims/run1372/write_up.py
Writes notes/storeys/two-days-by-kind.md and notes/storeys/two-days-by-kind.json (nothing else)."""
import json
R = json.load(open('sims/run1372/results.json'))

def code(st):
    if st['code'] == 'K': return 'K'
    if st['code'] == 'P': return 'P(%s)' % st['cycle_type_of_classes']
    if st['code'] == 'merge': return 'merge %d' % st['kept']
    return 'M%d' % st['kept']

PN = list(R['table_P24'][0]['partitions'])
SHORT = ['copy', 'copy kind', 'triple (6,7,8)', 'kind', 'carriers', 'twenty', 'room', 'fours/blocks', 'type', 'name', 'Q', 'colour', 'T3', 'Y', 'storey', 'hub level']
assert len(PN) == len(SHORT)

def table_md(T, title):
    hdr = '| k | cycles of g^k on the 240 | fixed | ' + ' | '.join(SHORT) + ' |'
    sep = '|' + '---|' * (3 + len(SHORT))
    lines = [hdr, sep]
    for row in T:
        lines.append('| %d | %s | %d | ' % (row['k'], row['root_cycles'], row['fixed_roots']) + ' | '.join(code(row['partitions'][p]) for p in PN) + ' |')
    return '\n'.join(lines)

def dist_md(d):
    return ', '.join('%s: %d' % (k, v) for k, v in d.items())

def frames_table(fr, groups=None):
    lines = ['| group | roots | frames moved (value: how many) | sum | one strict sign |', '|---|---|---|---|---|']
    for k, v in fr.items():
        if groups and not any(k.startswith(g) for g in groups): continue
        lines.append('| %s | %d | %s | %d | %s |' % (k, v['n'], dist_md(v['dist']), v['sum'], v['all_one_strict_sign']))
    return '\n'.join(lines)


import re
def cleank(d):
    return ', '.join('%s %d' % (re.sub(r"[()' ]|None", '', k).replace(',', ' '), v) for k, v in d.items())
def nonM(T):
    out = {}
    for row in T:
        d = [(SHORT[i], code(row['partitions'][PN[i]])) for i in range(len(PN)) if not code(row['partitions'][PN[i]]).startswith('M')]
        if d: out[row['k']] = d
    return out
def max_kept(T, col, below):
    i = SHORT.index(col)
    return max((row['partitions'][PN[i]]['kept'], row['k']) for row in T if row['k'] < below)
def step_table(steps, kmax):
    names = [n for n in steps[0]['frames_by_copy']]
    hdr = '| k | E8 part back | ' + ' | '.join(n.replace(' sixteen', ' S').replace(' mirror', ' M').replace('copy ', 'c') for n in names) + ' |'
    L = [hdr, '|' + '---|' * (2 + len(names))]
    for st in steps[:kmax]:
        cells = []
        for n in names:
            d = st['frames_by_copy'][n]['dist']
            cells.append(list(d)[0] if len(d) == 1 else dist_md(d))
        L.append('| %d | %s | ' % (st['k'], st['e8_part_back']) + ' | '.join(cells) + ' |')
    return '\n'.join(L)

S = R['stack_frames']
FX = R['P24_fixed_by_power']
md = []
A = md.append
A('# Two days by kind: the turn of 24 and the roof\'s turn of 30 on the 240 (run 1372)')
A('')
A('Note for us, 28 Nov 2026. Exact Python only (`sims/run1372/run.py`, `tower/e8.py`, `tower/stack.py`), one round, no Lean, no `lake`. Every number below is **computed** (integers and fractions), unless it says it is proven (a Lean fact named by its file) or a reading. Nothing here is on the map. Time is given as the tick; no space is used; gates are parked; no comparison with measurements.')
A('')
A('**Put in, said once.** The labels of every root are those of run 1369 (`notes/storeys/the-240-sorted.json`: E8 and its node order; colour from nodes 1 and 3, weak from node 2, hypercharge reading A, electric charge = T3 + hypercharge; the tower\'s four copies of the sixteen against their mirrors; the blocks). A ten is the sum of two copy labels of one kind, a one the sum of two of opposite kinds (from the coefficients on nodes 6, 7, 8, as in `notes/nuts/the-tower-drawn.md`, whose idea I copied and whose code I did not run: my own `run.py`). The words apply node 1 first, as `Physics/Tick/StoreyTurns`. That a turn is a day or a clock tick is we\'s picture and is not shown anywhere.')
A('')
A('**Searched first.** `registry.py find` and `seen.py` twice with different words each. Found CRY-117 (orders 2, 2, 6, 5, 8, 12, 18, 30; `P24 = A78 * T5`; "never 3 or 24 with the closing mirror for diagram words"), CRY-053/056/063 (the day of thirty), CRY-190, CRY-213/214, CRY-120 (the turn of the blocks of 64 is a different element: triality). No record sorts what either turn does to the kinds, and none gives frames moved by kind.')
A('')
A('The old tower\'s own words (`registry/variables.json`, status "tower", a sandbox setting, gates parked): DAY 24 = lcm(FLOOR_CLOCK 6, ROOF_CLOCK 8) ("the joint period of the floor\'s clock and the roof\'s beside it"); FLOOR_CLOCK 6 "period of the floor\'s colour clock (the triangle of NORs)"; ROOF_CLOCK 8 "period of the roof\'s octagon"; GEN_SPACING 8 "ticks between the three neutrino pulses, a third of the day"; GENERATIONS 3 (put in by hand).')
A('')
A('Legend of the tables. `g^k` is the k-th power of the turn. For each way of sorting the 240 roots: **K** = every root keeps its class (the classes are kept); **P(...)** = the classes are carried to each other, a permutation of the classes, with the cycle type of that permutation (`3^2` = two cycles of three, `1^3` = three classes kept); **Mn** = the classes are mixed, n of the 240 roots keep their class. "triple (6,7,8)" is the sorting by the coefficients on nodes 6, 7, 8 (storey 5, eight copies, six tens, the ones, each triple its own class); "kind" is storey 5 / copies / tens / ones; "twenty" is the 20 colourless, chargeless-in-Q roots with weak charge a half, sorted by weak sign; "room" the 20 roots with no charge of any kind; "name" is multiplet type, T3, Q and state, the copy not part of it.')
A('')
A('## 1. The turn of 24: nodes 1, 2, 3, 4, 5, 7, 8 (node 6 left out)')
A('')
A('**Which factor is which** (computed on the 240; the orders and the split are proven: `Physics/Tick/StoreyTurns.order_P24`, `P24_split`, `T5_A78_commute`): `g = A78 * T5 = T5 * A78`, `T5` (nodes 1 to 5, a D5) of order 8, `A78` (nodes 7, 8) of order 3. Checked equal as permutations of the 240: `g^8 = A78^2`, `g^16 = A78`, `g^3 = T5^3`, `g^9 = T5`. So **eight steps are the order-three part (turned twice)**, and **three steps are the order-eight part cubed (a generator of it)**.')
A('')
A('**The 24 steps, step by step.**')
A('')
A(table_md(R['table_P24'], 'P24'))
A('')
A('**Reading the table.** Three kinds of step:')
A('')
A('- **k = 8, 16: the order-three part alone.** Fixed root by root: all of storey 5 (40 roots, which includes the 8 carriers), the fourth copy (-3,-2,-1) and its mirror (3,2,1) (16 + 16): 72 fixed roots; the other 168 roots go in 56 cycles of three. Kept as classes: kind, the carriers, the twenty (by weak sign), the room, the two fours and three blocks, every name, every charge (Q, colour label, T3, Y), the hub level. Cycled: the copies, P(1^3 3^2): the three copies of the tower\'s kind go (1,0,0) -> (1,1,0) -> (1,1,1) -> (1,0,0) at k = 8 (the reverse at k = 16), and the three mirror copies go (-1,0,0) -> (-1,-1,0) -> (-1,-1,-1) -> (-1,0,0), the same way round by slab. The tens go round in two 3-cycles of whole tens, the ones in four 3-cycles of single roots. The storey label changes as a root moves from copy to copy (slab 6 -> 7 -> 8); that is why "storey" is M there. Root by root, every root of a copy goes to the root of the same name in the next copy (names kept in the copies: ' + str(R['g8_name_kept_in_copies']) + '; electric charge kept for all 240: ' + str(R['g8_Q_kept_all']) + ').')
A('- **k a multiple of 3 but not of 8 (k = 3, 6, 9, 12, 15, 18, 21): the order-eight part alone** (`g^k = T5^k`, since `A78^k = 1`). Every copy, every kind and every triple is kept (K): `T5` never moves a coefficient on nodes 6, 7, 8. It acts as rings of 8: two rings of 8 in each of the eight copies and five rings of 8 in storey 5 (computed), so no root of a copy is fixed. **The 12 ones are fixed by every power of `T5`** (at k = 3, 9, 15, 21: exactly the 12 ones; at k = 6, 12, 18 also 12 roots of the tens). **Names are not kept**: of the 64 roots of the tower\'s four copies none keeps its name at k = 3, 9, 12, 15, 21, 16 keep it at k = 6 and 18; the electric charge is kept for 24 of the 240 roots at k = 3 (computed). The carriers and the twenty are mixed at all of these.')
A('- **every other k: both parts at once.** Names, charges and carriers are mixed; the copies are cycled, P(1^3 3^2), exactly when 3 does not divide k (the order-3 part moves them). No root is fixed. Only k = 24 is the identity.')
A('')
A('**After 3 steps: what happens to names inside a copy** (computed). `g^3` keeps every copy and every root\'s triple, and moves the 64 roots of the tower\'s four copies so that **no root keeps its name** (0 of 64) and %d of the 64 roots turn a coloured root into a colourless one (quark to lepton), %d colourless to coloured, %d coloured to coloured, %d colourless to colourless. Name to name (sixteens only): %s. So an eighth of a turn of storey 5, three times, **does turn a quark into a lepton** (d -> nu, e -> u, nu^c -> d^c, u^c -> e^c, four roots each) and also an up into a down. Inside every copy `T5^3` is two rings of eight (the same for all eight copies).' % (
    R['g3']['quark_lepton']['coloured_to_colourless'], R['g3']['quark_lepton']['colourless_to_coloured'], R['g3']['quark_lepton']['coloured_to_coloured'], R['g3']['quark_lepton']['colourless_to_colourless'],
    '; '.join('%s x%d' % (k, v) for k, v in R['g3']['crosstab'].items())))
A('')
A('**After 8 steps: the copies** (computed): copy map (tower\'s kind): %s; mirrors: %s; the **fourth copy (-3,-2,-1) is fixed root by root, and so is its mirror (3,2,1)**; storey 5 is fixed root by root. Fixed roots by kind: %s; moved: %s.' % (
    '(1,0,0)->(1,1,0), (1,1,0)->(1,1,1), (1,1,1)->(1,0,0)', '(-1,0,0)->(-1,-1,0), (-1,-1,0)->(-1,-1,-1), (-1,-1,-1)->(-1,0,0)', cleank(R['g8_fixed_roots_by_kind']), cleank(R['g8_moved_roots_by_kind'])))
A('')
A('**The cycles of the turn on the 240** (computed): ' + '; '.join('%d of length %d (%s)' % (c['count'], c['length'], ', '.join('%s %d' % kv for kv in c['kinds'].items())) for c in R['cycles_P24']) + '. By kind: six cycles of 24 (two made of the tower\'s three copies, two of the three mirror copies, two of the tens); the fourth copy and its mirror are two rings of 8 each; storey 5 is five rings of 8; the ones are four rings of 3; the other tens two rings of 6.')
A('')
A('**The special sets under the order-three part (k = 8, 16):** the twenty (8 in the eight copies, one each, and 12 in the tens; all at hub level +-3): 2 fixed (the member in the fourth copy and the member in its mirror), the other 18 in six 3-cycles, each weak sign kept (' + str(R['twenty_facts']['g8_keeps_each_weak_sign']) + '). The room (8 in the copies, one each, and the 12 ones): 2 fixed at k = 8, the 12 ones fixed at k = 3, 9, 15, 21 and every power of `T5`. The 8 carriers (6 colour roots, 2 weak roots, in storeys 1 to 3) are fixed root by root exactly at k = 8, 16, 24 (computed: carriers fixed per power in `results.json`, `P24_fixed_by_power`) and mixed at every other k. The two fours and the three blocks are each kept (K) at k = 8, 16, 24 only.')
A('')
A('**The eight wires** (the eight directions of the whole space the roots span; reading: the wires of run 1369 are the weight-nought directions). Fixed dimension of `g^k` on the 8-space, k = 1..24: ' + ', '.join('%d:%d' % tuple(x) for x in R['wires_P24']['fixed_dimension_by_power']) + '. Characteristic polynomial of g: ' + R['wires_P24']['charpoly_factored'] + '. So the order-three part (k = 8) fixes 6 of the 8 wire directions and turns a plane; the order-eight part (k = 3) fixes 3.')
A('')
A('## 2. The roof\'s turn of 30: all eight node mirrors')
A('')
A('Eight cycles of 30 on the 240, none fixed under any power below 30 (CRY-053, computed again; proven in Lean as `Turn.thirty_is_shift`, `no_root_fixed`). Its 15th power is minus the identity (computed here: %s; proven in Lean, CRY-053).' % R['roof30_g15_is_minus_one'])
A('')
A(table_md(R['table_ROOF30'], 'ROOF30'))
A('')
bad = [k for k, d in nonM(R['table_ROOF30']).items() if k != 30]
mq = max_kept(R['table_ROOF30'], 'Q', 30)
A('**Reading.** The only power below 30 whose table is not all "mixed" is k = ' + str(bad) + ' (computed): the 15th, minus the identity. (1) **No power below 30 keeps every copy**: copy is K only at k = 30; at k = 15 every copy goes to its mirror copy, P(1 2^4), the "no copy" class stays, and kind goes sixteen <-> mirror, P(1 2). (2) **No power below 30 keeps the charges**: Q, colour, T3, Y are K only at k = 30; at k = 15 each is a permutation of its classes (a charge to minus itself). The most roots that keep their Q for any k below 30 is %d (at k = %d). (3) At k = 15 the kinds (storey 5 / copies / tens / ones), the carriers (as a set), the room, the two fours and three blocks and the storey are kept as classes, and the twenty\'s two weak signs are swapped. (4) The wire part is fixed nowhere below 30 (fixed dimension 0 for k = 1..29); the characteristic polynomial is %s (the 30th cyclotomic polynomial).' % (mq[0], mq[1], R['wires_ROOF30']['charpoly_factored']))
A('')
A('**The hub level along a cycle** (computed; the hub level is the coefficient on node 4). Along each of the eight 30-cycles the level runs up and down and returns, its sum along the cycle is nought, and it changes by at most 1 per step except in one cycle (one step of 2). Maxima of |level| along the eight cycles: ' + ', '.join(str(x['max_abs_level']) for x in R['roof30_hub_cycle_stats']) + '. The sequences (one per cycle, in step order):')
A('')
for i, c in enumerate(R['roof30_cycles_detail']):
    A('- cycle %d: %s' % (i + 1, ' '.join(str(x) for x in c['hub_levels_along'])))
A('')
A('')
A('Each cycle visits many kinds (the kinds of its 30 roots: ' + '; '.join('%s' % c['kinds'] for c in R['roof30_cycles_detail']) + ').')
A('')
A('')
A('## 3. The turn of 12 (storey 6) and of 18 (storey 7), briefly')
A('')
n6, n7 = nonM(R['table_T6']), nonM(R['table_T7'])
fmt = lambda d: '; '.join('k = %d: %s' % (k, ', '.join('%s %s' % c for c in v)) for k, v in d.items() if k not in (12, 18))
A('Computed. **Turn of 12 (nodes 1 to 6):** cycles on the 240 (full list in `results.json`, `cycles_T6`): six fixed roots (the ones), six 3-cycles, and 12-cycles that mix storey 5, copies and tens. It keeps no copy, no kind and no charge at any power below 12. Everything it does to the sorting below 12: ' + fmt(n6) + '; k = 12 is the identity. **Turn of 18 (nodes 1 to 7):** two fixed roots (ones); the 18-cycles mix copies, tens and storey 5. Everything it does to the sorting below 18: ' + fmt(n7) + '; at k = 9 it is an involution with two fixed roots (not minus the identity) that swaps the copies in pairs, keeps kind, carriers, room, the fours and blocks, and storey as classes, as the roof\'s 15th power does, but it moves the hub level (M). It keeps no copy and no charge below 18. k = 18 is the identity.')
A('')
A('Turn of 12:')
A('')
A(table_md(R['table_T6'], 'T6'))
A('')
A('Turn of 18:')
A('')
A(table_md(R['table_T7'], 'T7'))
A('')
A('The storey 5 turn alone (`T5`, order 8) and the order-three part alone (`A78`, order 3) as permutations of the 240 are in `results.json` (`table_T5`, `table_A78`); `T5` keeps every copy at every power (it never moves a coefficient on nodes 6, 7, 8) and `A78` keeps the carriers, the twenty, the room, all names and charges at every power (it only moves the copies, tens and ones among themselves).')
A('')
A('## 4. With the closing node\'s mirror added (the stack): frames moved after a full period')
A('')
A('A frame number is the closing coefficient of a nine-vector (`Nine`); the 240 roots start at frame 0; a step is the E8 word and then the closing node\'s mirror (`stack.mirror(C9, ...)`); "pure shift" means the E8 part comes back and only the frame number changed (`Nine.shiftBy`). Scan of the first 400 powers of the 9 by 9 table:')
A('')
A('| word | first power that is a pure shift (not the identity) | first power that is the identity |')
A('|---|---|---|')
for nm, v in R['stack_scan'].items():
    A('| %s | %s | %s |' % (nm, v['first_power_that_is_a_pure_shift_or_identity'], v['identity_at']))
A('')
A('**The day of thirty.** Thirty nine-turns: the E8 part returns (%s), and the frame number of each root moves by the pairing with the vector beta = (-7,-9,-12,-15,-10,-6,-3,-1) (computed, sign + checked on all 240; proven in Lean as `Turn.thirty_is_shift`). The frame counts are the hub\'s: %s (CRY-053, CRY-056). Per root the frame moved equals the hub level for only %d roots and its minus for %d: the relabelling by the 70 mirrors (CRY-056) is not the identity. **By kind:**' % (S['roof_30']['e8_part_returns'], S['roof_30']['frame_counts'], S['roof_30']['hub_level_equals_frame_moved_roots'], S['roof_30']['frame_equals_minus_hub_level_roots']))
A('')
A(frames_table(S['roof_30']['frames']))
A('')
A('Copy sums (the sums of frames moved over the 16 roots of a copy): %s. For the tower\'s four copies in the order (1,0,0), (1,1,0), (1,1,1), (-3,-2,-1) the sums are -24, -8, 8, 24: equally spaced (16 apart), mean per root -3/2, -1/2, 1/2, 3/2; the sum is linear in the copy\'s label (-24, +16, +16 per unit on nodes 6, 7, 8 respectively; computed from the four numbers, the fourth label -3,-2,-1 fits). The mirrors move the opposite way. **No copy moves all one way** (the day\'s shift splits no copy, as `ArrowSplits.day_splits_no_copy`). **The twenty** (listed root by root with weak sign and hub level in `results.json`) run through the whole range -6 to 6 (counts -6:1, -5:1, -4:2, -3:2, -2:2, -1:1, 0:2, 1:1, 2:2, 3:2, 4:2, 5:1, 6:1). **The carriers** move -4, -3, -2, -2, 2, 2, 3, 4 (none at 0, none at +-1).' % S['roof30_copy_sums'])
A('')
A('**The turn of 24 with the closing mirror.** Three computed facts.')
A('')
A('(a) With the closing mirror added in the plain way (E8 word of the turn of 24, then the closing mirror) the nine-word has **finite order 8**: its eighth power is the identity (so also the 16th and the 24th), and no power before that is a pure shift. Why (computed, and the reason is in the diagram): the closing node hangs on node 8, so nodes 7, 8, 9 are a chain of three nodes (A3, turn of order 4) instead of two (A2, order 3), and nodes 1 to 5 stay a D5 (order 8); the two parts still commute and the order is lcm(8, 4) = 8. **So one period is not a pure shift by any vector: it is the zero shift. The 24 does not survive the closing mirror, and no frame is moved after 8 or 24 steps, for any root** (every group in the tables: 0). Nor does 3 appear. Frames after each of the first 8 steps (each root of a copy moves alike; storey 5 never moves):')
A('')
A(step_table(S['turn24_closing_steps'], 8))
A('')
A('Reading the table (computed): along the way the frames do move, one copy at a time. At step 1 every root of (1,0,0) is one frame up, at step 2 every root of (1,1,0), at step 3 every root of (1,1,1), at step 4 none; the fourth copy (-3,-2,-1) is one frame down at steps 1, 2 and 3 and not at step 4; each mirror copy does the opposite of its partner. The pattern then repeats from step 5 (frames have period 4, the E8 part period 8): a bump of one frame that walks through the three copies of the tower\'s kind, one a step, and rests on the fourth step, while the fourth copy is carried down for those three steps (the frames moved by the four copies add to nought at every step). It is the three-plus-one beat of the chain 7, 8, 9 (order 4); it is not a shift, since nothing is moved after the period.')
A('')
sg = S['turn24_signturned']
A('(b) With the sign turned (minus one on the E8 part, which is an element of the E8 Weyl group, then the closing mirror) the nine-word has **a pure shift after 8 steps** (the first power below 400 that is a pure shift; it is not the identity). The frame moved by a root depends **only on its copy label** (c6, c7, c8): it is -4 c6 + 8 c7 - 8 c8; the shift vector is d = %s, of length squared %d, not a root, blind to nodes 1 to 5 (so every root of a copy moves by the same amount, and every copy is split, one way each). Frames moved after 8 steps, by kind:' % (R['signturned_shift_vector']['d'], R['signturned_shift_vector']['length_squared']))
A('')
A(frames_table(sg['frames']))
A('')
A('**The three copies of the tower\'s kind do not move alike, and the fourth is not the odd one out: (1,0,0), (1,1,0), (1,1,1) move -4, +4, -4 and the fourth (-3,-2,-1) moves +4; each mirror copy the opposite of its partner.** Storey 5, the first four and the carriers do not move at all; the tens and ones move by -8, 0 or 8; the twenty by -8 to 8 in steps of 4. This repeats nothing of the 24: the period is 8, and the step 3 does not appear.')
A('')
A('(c) With the closing mirror and the turn of storey 5 alone (nodes 1 to 5, 9) or the order-three part alone (nodes 7, 8, 9) the words are of finite order 8 and 4 (identity, no shift).')
A('')
A('## 5. The machine\'s other proven shifts, frames moved by kind')
A('')
A('A shift by d moves the root a by `pair(a, d)` frames (`Nine.shiftBy`). The ones tied to a step of the machine by a proven theorem (`Physics/Stack/MachineShiftsRank`, CRY-190, CRY-049/123/128): the place rule\'s root rho, the place\'s four arms (an arm\'s mirror a frame apart is the shift by the arm; the arms are the roots of `HopAndDay`, rebuilt here: arm = hlf(s) - rOne for the four sign triples), minus twice the place (the four arm shifts in turn), the day\'s shift beta, and the top root (the closing mirror with the top root\'s mirror). Frames moved by kind (full tables, with the twenty root by root, in `results.json`, `other_shifts`):')
A('')
for nm, v in R['other_shifts'].items():
    A('**%s** (vector %s, length squared %d; counts over the 240: %s)' % (nm, v['vector'], v['length_squared'], dist_md(v['counts'])))
    A('')
    A(frames_table(v['frames'], groups=['storey', 'copy', 'the tens', 'the ones', 'carriers', 'the twenty', 'the room']))
    A('')
    A('The twenty root by root: %s' % [t['value'] for t in v['twenty']])
    A('')
A('**What these tables say, by kind (computed):**')
A('')
A('- **rho (the place rule\'s root): the three copies of the tower\'s kind move alike, and the fourth differently.** Each of (1,0,0), (1,1,0), (1,1,1) has frames {-1:1, 0:10, 1:5} (sum +4), the fourth (-3,-2,-1) has {-2:1, -1:10, 0:5} (sum -12); the mirrors the opposite. (The mean per root +1/4 for each of the three and -3/4 for the fourth: the same 1:1:1:-3 split as node 6\'s direction.) No copy is split.')
A('- **The four arms: all eight copies move alike** (each {-1:4, 0:8, 1:4}, sum 0), the ones do not move at all, the carriers move {-1:3, 0:2, 1:3}. The twenty: arm 1 moves none; arm 2 moves all 20 by +-1 (ten each way); arm 3: {-1:4, 0:12, 1:4}; arm 4: {-1:6, 0:8, 1:6}. Minus twice the place (the four arms in turn): the same pattern doubled (copies {-2:4, 0:8, 2:4}; carriers {-4:1, 0:6, 4:1}; the twenty +-2, ten each way).')
A('- **The day\'s shift beta:** as in section 4: the three copies (1,0,0), (1,1,0), (1,1,1) have sums -24, -8, 8, the fourth 24; no copy split.')
A('- **The top root:** it does not move storey 5, the first four or the carriers; it moves a whole copy by the same amount: (1,1,1) up one, (-3,-2,-1) down one, (1,0,0) and (1,1,0) not at all; mirrors opposite (those two copies are split, strictly one way). The tens move {-1, 0, 1} twenty each.')
A('- **A root\'s two mirrors a frame apart, for every root as the shift** (table `root_shift_table` in `results.json`: for each class of moving root and each class moved): a root of a copy moves **its own copy only up** ({0: 80, 1: 160, 2: 16}: no root of its own copy moves down) and moves the other copies of its own kind both ways ({-1: 80, 0: 160, 1: 16}) and its own mirror copy only down ({-2: 16, -1: 160, 0: 80}); a root of storey 5, or of the ones, moves the ones not at all and the carriers: storey 5 moves carriers {-2..2}, the ones move carriers by 0 only; a root of a carrier moves the ones by 0; storey 5 moves every copy by {-1: 160, 0: 320, 1: 160} (alike, 8 copies), the tens move every copy by {-1: 240, 0: 480, 1: 240}.')
A('')
A('## 6. Failed predictions and slips')
A('')
A('Predictions were saved in `sims/run1372/lab_notes.md` before the first real run. **Held:** (1) the factors (`g^8 = A78^2`, `g^3 = T5^3`); (2) eight steps cycle the three copies in label order and keep every name, fix storey 5 and the fourth copy and its mirror; (3) three steps keep every copy, change names, turn quarks into leptons, do not keep the electric charge; (4) no power of the roof turn below 30 keeps every copy or the charges; the 15th is minus one; (5) the closing mirror makes the turn of 24 of order 8 (the guess "24 does not survive" held). **Failed / not foreseen:** the brief\'s hope of a pure shift after a period of the turn of 24 with the closing mirror failed (the period is the identity; 24 is gone); I did not foresee that the sign-turned word gives a pure shift after 8 steps (frames -4, +4, -4, +4 over the four copies, the three of the tower\'s kind not alike), nor the equal spacing -24, -8, 8, 24 of the roof\'s copy sums. **Slip:** the first run crashed writing the JSON (tuple keys); fixed. **Not checked:** the closing mirror at other places of the word is a conjugate (by the textbook rule for words on a diagram without loops), not rerun; the 255 subset words of CRY-117 were not recomputed (cited).')
A('')
A('## 7. The old tower\'s day of 24: the match is an open lead')
A('')
A('What is the same: a day of 24 = 8 x 3. The diagram has exactly this period once among products of node mirrors in the diagram\'s order (CRY-117, computed; proven: `order_P24`), as a D5 turn of order 8 beside a turn of order 3 of nodes 7 and 8 that commutes with it. The tower\'s DAY is lcm(6, 8) with GEN_SPACING 8 ("a beat every 8 ticks lands on three phases"; "the roof\'s beat does the walking"; tower status, sandbox, gates parked). New in this run (computed): after **8 steps of the 24 the roof-like part (the order-8 turn of storey 5) has come back to the start and the order-3 part has moved by one third, which carries the three copies of the tower\'s kind round by one place with every name kept**; after 24 steps all is back; after 3 steps the three-part is back and the 8-part has turned an eighth three times, names changing inside a copy. So the shape "three things, one step every 8 ticks of 24, each step a third of the cycle" is there in the diagram with these two turns as the mechanism, and the roles are the tower\'s (8 for the beat, 3 for the phases). **What does not match:** the diagram\'s 3 is nodes 7 and 8, not the colour triangle (node 3\'s storey, order 6); node 6 is left out; and the **closing mirror kills the 24** (order 8 with it, or a shift of period 8 only with the sign turned), so the 24 is a property of the E8 part alone and no frame is moved by a day of 24 (the stack\'s frame does not step on it). **Tried:** the turns of all storeys and the fours and arms (CRY-117), every power of the 24 on every multiplet, the closing mirror in two readings (plain, sign-turned), the roof\'s thirty beside it. **Not tried:** words out of diagram order beyond CRY-117\'s sample; the floor clock of 6 realised as a turn that commutes with a turn of 8 (the diagram has no such pair: the 8 needs nodes 1 to 5, and the nodes left over are 7 and 8, an A2); what a clock is on the clean crystal; any way the machine would take the 24-turn as its step. Neither a coincidence nor a derivation.')
A('')
A('## 8. Standing')
A('')
A('All tables are computed on the 240 roots with the put-in labels above (one round, no second read). The order and the split of the turn of 24 are proven in Lean (`Physics/Tick/StoreyTurns`); the order of the roof turn and its pure shift are proven (`Physics/Stack/Turn`); the pairing rule for shifts (`Nine.shiftBy`) and the shifts by rho, arms, beta are proven as shifts (`MachineShiftsRank`, `Turn`); the cycle structure, the per-kind sorting and every count above are Python only. A hostile read is still owed. No record was written.')
open('notes/storeys/two-days-by-kind.md', 'w').write('\n'.join(md) + '\n')
print('md written', len('\n'.join(md)))

# ----------------------------------------------------------------- hand-back JSON
def compact_rows(T):
    out = []
    for row in T:
        out.append({'k': row['k'], 'cycles': row['root_cycles'], 'fixed': row['fixed_roots'],
                    **{SHORT[i]: code(row['partitions'][PN[i]]) for i in range(len(PN))}})
    return out
HB = {
    'run': 1372,
    'searched': 'registry find and seen.py twice each with different words: CRY-117 (orders, P24 = A78*T5, the closing mirror: never 3 or 24), CRY-053/056/063 (day of thirty), CRY-190, CRY-213/214, CRY-120 (triality turn, a different element); no record sorts the turns by kind or the frames moved by kind.',
    'put_in': ['labels of run 1369 (colour, weak, hypercharge reading A, Q = T3 + Y, copies/mirrors, blocks)',
               'tens = sum of two copy labels of one kind, ones = of opposite kinds (read off nodes 6,7,8; idea from the drawing, own code)',
               'words apply node 1 first (as StoreyTurns); the lift to nine-vectors is the E9 mirrors on of_pair coordinates (frame = closing coefficient)',
               'the sign-turned word (minus one on the E8 part, an E8 Weyl element) is a variant tried here, put in'],
    'predictions': open('sims/run1372/lab_notes.md').read().split('## Predicted before (saved before the first run)')[1].strip(),
    'turn24': {
        'factors': R['turn24_factors'],
        'step_table': compact_rows(R['table_P24']),
        'cycles_on_240': R['cycles_P24'],
        'g8': {'copy_to_copy': R['g8_copy_to_copy'], 'fixed_roots_by_kind': R['g8_fixed_roots_by_kind'], 'names_kept_in_copies': R['g8_name_kept_in_copies'], 'Q_kept_all': R['g8_Q_kept_all'], 'twenty': R['twenty_facts'], 'room': R['room_facts'], 'carriers': R['carrier_facts']},
        'g3': R['g3'],
        'T5_powers': R['T5_powers_names'],
        'wires': R['wires_P24'],
    },
    'turn30': {'step_table': compact_rows(R['table_ROOF30']), 'cycles': R['cycles_ROOF30'], 'g15_is_minus_one': R['roof30_g15_is_minus_one'],
               'hub_levels_along_cycles': [c['hub_levels_along'] for c in R['roof30_cycles_detail']], 'hub_cycle_stats': R['roof30_hub_cycle_stats'], 'wires': R['wires_ROOF30']},
    'turn12_18': {'T6': {'orders': 12, 'cycles': R['cycles_T6'], 'step_table': compact_rows(R['table_T6'])},
                  'T7': {'orders': 18, 'cycles': R['cycles_T7'], 'step_table': compact_rows(R['table_T7'])}},
    'with_closing_mirror': {'scan': R['stack_scan'], 'roof30': {k: v for k, v in S['roof_30'].items()}, 'roof30_copy_sums': S['roof30_copy_sums'],
                            'turn24_plain_at_8_and_24': S['turn24_closing_at_8'], 'turn24_plain_steps': S['turn24_closing_steps'],
                            'turn24_signturned': S['turn24_signturned'], 'signturned_shift_vector': R['signturned_shift_vector'], 'signturned_value_per_copy': S['signturned_value_per_copy']},
    'other_shifts': R['other_shifts'],
    'failed_predictions': ['the brief\'s hope of a pure shift after a period of the turn of 24 with the closing mirror: the plain word has order 8 (identity, zero shift); 24 does not survive',
                           'not foreseen: the sign-turned word is a pure shift after 8 steps with frames -4, +4, -4, +4 over the four copies',
                           'not foreseen: the roof\'s copy sums are equally spaced -24, -8, 8, 24'],
    'leads': ['the old tower\'s 24 = 8 x 3 with a beat of 8 landing on three phases: in the diagram 8 steps of the turn of 24 cycle the three copies with every name kept (the order-3 part) while the order-8 part is back; shape match with a mechanism in the diagram, neither coincidence nor derivation; the closing mirror kills the 24 (order 8)',
              'rho moves the three copies of the tower\'s kind alike and the fourth differently (1:1:1:-3), the arms move all copies alike',
              'the sign-turned stack word of the turn of 24 splits every copy (frames -4, +4, -4, +4): its shift is -4 x a vector of length squared 4 blind to nodes 1 to 5'],
    'plain_summary': [
        'The turn of 24 is the turn of storey 5 (order 8) beside the turn of nodes 7 and 8 (order 3); computed on the 240: eight steps are the order-3 part, three steps the order-8 part.',
        'Eight steps cycle the three copies of the tower\'s kind (1,0,0) -> (1,1,0) -> (1,1,1) -> (1,0,0), and the mirrors the same way, keeping every name and every charge; storey 5, the fourth copy and its mirror are fixed root by root.',
        'Eight steps also keep the carriers, the twenty, the room, the two fours, the three blocks and the hub level as sets; the tens go round in 3-cycles, the ones in 3-cycles.',
        'Three steps keep every copy but change names inside it: no root of the tower\'s four copies keeps its name, 8 coloured roots go to colourless (d -> nu and the like) and 8 back; the charge is kept for 24 of 240 roots.',
        'The roof\'s turn of 30 keeps no copy and no charge at any power below 30; its 15th power is minus one (copies to mirrors, charges flipped); the hub level runs up and down along each 30-cycle and sums to nought.',
        'The turns of 12 and 18 keep no copy, no kind and no charge below their own period (18 also has a minus-one at 9).',
        'Add the closing mirror: the day of thirty is a pure shift by the pairing with beta (copy sums -24, -8, 8, 24 over the three copies and the fourth, no copy split); the turn of 24 with the closing mirror has order 8, so one period is the zero shift and the 24 is gone; along the way a one-frame bump walks through the three copies one a step, the fourth carried down.',
        'With the sign turned the stack word of the turn of 24 is a pure shift after 8 steps, frames -4, +4, -4 over the three copies and +4 over the fourth: they do not move alike.',
        'Other shifts: rho moves the three copies alike and the fourth differently (1:1:1:-3), the four arms move all eight copies alike and leave the ones still, the top root moves only the copies (1,1,1) and (-3,-2,-1).',
        'The old tower\'s 24 stays an open lead: the shape (8 steps landing on three phases of 24) is in the diagram, but the closing mirror kills it and the diagram\'s 3 is nodes 7, 8, not the colour triangle.'],
}
json.dump(HB, open('notes/storeys/two-days-by-kind.json', 'w'), indent=1)
print('json written')
