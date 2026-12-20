# Run 2413: the universe, one modem both ways, an observer that sees only the screen

**Searched first.** Registry: nothing that states how many ticks of a chronon's bits fix its root (CRY-1696 and CRY-1757
are about what a bit reads, not about recovering the root). Code: `machine.loop`'s readers were handed the engine
itself; `observer.Observer` held a depth and no eyes.

**What is built (code, `src/python/physics/`).**
- `machine.world.World.bits(t0, n)`: the machine's only output. For every chronon ever added: its tag, birth, death and
  its four bits a tick, $g_s(C_4^{\,i} a) = \langle W^s C_4^{\,i} a, \theta\rangle$. Whole numbers and strings. A window
  not yet ticked is refused: the machine never runs for a reader. Annihilated chronons are kept with their tick of death.
- `modem.modem.Modem`, one object both ways: `send` (a name and plain data to roots on holons; whole bodies only),
  `read` (bits to data and labels), and `inside` / `demodulate` / `name` for us.
- `observer.Observer.look(modem, t0, n)`: the observer's eyes. It calls `modem.read` only, then reads each link vector
  with space-time's form. It has no hands: preparing is the user's (`Universe.prepare`).
- `universe.Universe`: thin. A machine, its modem, observers; the game loop `run`; `put_ins()` lists the put-ins its
  parts use (from config); `numbers()` shows the machine's own whole numbers.
- Three put-ins entered in config, priced as switches: `world_crossing`, `world_meeting`, `modem_placement`.

**Predicted.** (1) The modem can name every chronon from its bits alone, so no root needs to cross: the rows
$\theta^{\mathsf T} G\, W^s C_4^{\,i}$ should reach rank 8 within a day. (2) A glimpse is the same whenever it is taken.
(3) Hydrogen on the screen: Q Q Q and L, each place growing by the same four numbers a day, in different directions.

**Results (tests/test_universe.py, 6 pass).**
- Rank of the rows over the first $k$ ticks: $3, 4, 5, 6, 7, 8$ for $k = 1..6$. **Six ticks of four bits fix a root;**
  from a day of bits all 240 roots are recovered exactly. So the observer needs no root: the dictionary works on bits.
- Everything a glimpse holds is plain data or a label (proton, electron, a positron and an electron that annihilate at
  tick 0, a neutron).
- A window read after one year and after four years is identical.
- Hydrogen: labels (Q, Q, Q) and (L,); after $d$ days each place is $d$ times its first day's.
- The universe lists its put-ins: `modem_placement`, `world_crossing`, `world_meeting`.

**Slips.** None in the run. The first version gave the observer a `prepare`; corrected in the session: the observer only
looks at the screen, the user prepares.

**Limits.** The observer's depth does not act yet (no lens in `look`). The observer stands outside the machine; that it is
made of the machine's chronons is not modelled. The package-wide rule (observer folders import only the modem and
config) is not yet enforced: today `atoms`, `light`, `quantum`, `thermo`, `observer` and `pipeline` still import the
machine directly. `demodulate` re-reads the whole history each call: slow for long runs.

- Driver removed from the package on 15 Dec, last in commit 1facc051: modem.modem.Modem.inside.
