# Lab Notes: A2 `SharedLines`

**Status:** Exploration (leads, not results).

## Searched first
- `.venv/bin/python scripts/registry.py find "shared line cube axis face diagonal"` -> 0 hits; `"speed of light direction cube axis"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "shared line face diagonal"` -> 0 hits; `"direction-dependent speed of light"` -> 1 hit (`notes/seven-plus-one-sketch.md` line 111).
- Inspected `Physics/SpaceTime/TwoTimes.lean` and `spine/predictions-firm.md` for exact conventions ($s_0 = \frac{1}{2}(1,1,1), s_1 = \frac{1}{2}(1,-1,-1), s_2 = \frac{1}{2}(-1,1,-1), s_3 = \frac{1}{2}(-1,-1,1)$, $T = \sum_{j=0}^3 a_j$, $\vec{x} = \sum_{j=0}^3 a_j s_j$, $Q(n) = n_x^2 n_y^2 + n_x^2 n_z^2 + n_y^2 n_z^2$).
- `ls -la sims/batch5/SharedLines notes/batch5/SharedLines.md` -> both free.

## Predictions (written BEFORE running any script)
1. **Two shared links ($k = 2$, $36$ kinds, $6$ pairs $\{i, j\}$):**
   - For $p = a_i n_i + a_j n_j$ ($a_i, a_j \in \mathbb{Z}$), $T = a_i + a_j$ and $\vec{x} = \frac{T}{2}(s_i + s_j) + \frac{a_i - a_j}{2}(s_i - s_j)$.
   - At **one fixed instant $T$** ($a_i - a_j \in 2\mathbb{Z} + T$), the shared set is a **1D line along the face diagonal $s_i - s_j$** (length $\sqrt{2}$, lattice spacing $\sqrt{2}$ along the line).
   - From instant $T$ to $T + 1$, the line shifts in the perpendicular **cube-axis** direction $\frac{1}{2}(s_i + s_j)$ (plus a half-lattice shift $\pm \frac{1}{2}(s_i - s_j)$ along itself); from $T$ to $T + 2$, it translates purely by the cube-axis unit vector $s_i + s_j$.
   - Over all 6 pairs $\{i, j\}$: **6 distinct unoriented face-diagonal line directions** (each shared by 6 kinds) and **3 distinct cube-axis drift directions** (each shared by 2 opposite pairs, i.e., 12 kinds).
2. **Three shared links ($k = 3$, $16$ kinds, $4$ triples missing $l$):**
   - With $a_l = 0$ and $T = a_i + a_j + a_k$, $\vec{x}\cdot s_l = -T/4$.
   - At **one fixed instant $T$**, the shared set is a **2D plane** (a 2D triangular lattice) orthogonal to the **body diagonal $s_l$**, with normal offset $-\frac{T}{3}s_l$.
   - From instant $T$ to $T+1$, this plane translates along the **body diagonal $-s_l$** (step $-\frac{1}{3}s_l$ normal to the plane).
   - Over all 4 triples: **4 distinct body-diagonal plane normals / drift directions** (each shared by 4 kinds).
3. **One shared link ($k = 1$, $16$ kinds, $4$ singletons $\{i\}$):**
   - At one instant $T = a_i$, a **single point** $\vec{x} = T s_i$, moving along the **body diagonal $s_i$** (4 directions).
4. **Full set of directions, angles, and comparison with `spine/predictions-firm.md`:**
   - Angles between distinct unoriented directions:
     - Among the 6 face diagonals: $60^\circ$ (adjacent, $\cos\theta = 1/2$) and $90^\circ$ (orthogonal pairs, $\cos\theta = 0$).
     - Among the 3 cube axes: $90^\circ$.
     - Among the 4 body diagonals: $\arccos(1/3) \approx 70.53^\circ$ (supplementary $109.47^\circ$).
     - Cube axis vs face diagonal: $45^\circ$ and $90^\circ$.
     - Cube axis vs body diagonal: $\arccos(1/\sqrt{3}) \approx 54.74^\circ$.
     - Face diagonal vs body diagonal: $\arccos(\sqrt{2/3}) \approx 35.26^\circ$ and $90^\circ$.
   - Comparison with `spine/predictions-firm.md` ($Q(n) = n_x^2 n_y^2 + n_x^2 n_z^2 + n_y^2 n_z^2$):
     - **Cube axes** ($Q = 0$, zero dispersive correction) coincide with the **$k=2$ drift directions**, NOT the instantaneous shared lines.
     - **Face diagonals** ($Q = 1/4$, intermediate correction) coincide with the **$k=2$ instantaneous shared lines**.
     - **Body diagonals** ($Q = 1/3$, maximum dispersive correction) coincide with the **$k=3$ plane normals / drift directions** and **$k=1$ point trajectories**.

## Results (computed exactly in SymPy via `analyze.py`)
- **$k = 2$ (36 kinds, 6 pairs $\{i, j\}$):** Every pair gives $\vec{x}(T, m) = \frac{T}{2}(s_i + s_j) + \frac{m}{2}(s_i - s_j)$ ($m = a_i - a_j \equiv T \pmod 2$).
  - At fixed instant $T$: a 1D line along the **face diagonal** $s_i - s_j$ (spacing $\sqrt{2}$, $Q = 1/4$).
  - From $T$ to $T + 1$: translates perpendicular to itself along the **cube axis** $\frac{1}{2}(s_i + s_j)$ ($Q = 0$, with parity shift $\frac{1}{2}(s_i - s_j)$ along the line; pure cube-axis step $s_i + s_j$ for $\Delta T = 2$).
  - Example $\{1,2\}$: $\vec{x} = (T/2, m/2, m/2)$, line along $(0, 1, 1)$, drift along $(1, 0, 0)$.
- **$k = 3$ (16 kinds, 4 triples missing $l$):** $\vec{x} \cdot s_l = -T/4$.
  - At fixed instant $T$: a 2D `{111}` triangular-lattice plane orthogonal to the **body diagonal** $s_l$ ($Q = 1/3$), spanned by two face diagonals (e.g. $(1,0,-1), (0,1,-1)$ for $l=1$).
  - From $T$ to $T+1$: plane shifts along $-s_l$ with normal offset $-\frac{T}{3} s_l$.
- **$k = 1$ (16 kinds, 4 singletons $\{i\}$):** Single point $\vec{x} = T s_i$ moving along body diagonal $s_i$.
- **All distinct directions ($13$ lines total):** $3$ cube axes ($Q = 0$), $6$ face diagonals ($Q = 1/4$), $4$ body diagonals ($Q = 1/3$). Pairwise angles verified exactly ($45^\circ, 90^\circ$ cube-face; $54.74^\circ$ cube-body; $35.26^\circ, 90^\circ$ face-body; $60^\circ, 90^\circ$ face-face; $70.53^\circ$ body-body).

## Slips and limits
- **Status:** Exploration: leads, not results.
- Minor script fix during verification: SymPy `.subs(a_i + a_j + a_k, T)` needed `.subs(a_k, T - a_i - a_j)` because $-1/4$ was distributed.
- All pre-run predictions held.
