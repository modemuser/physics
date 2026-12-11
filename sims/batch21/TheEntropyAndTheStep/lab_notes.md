# T6 `TheEntropyAndTheStep`: Lab Notes

**New relative to:** `notes/batch20/EntropyFromThePair.md` (`S6`), `CRY-582` (`a = 1.1435 l_P` / `2.287 l_P` bound), `CRY-1203` (`C_1` 128 wires).
**Spine section:** `The temperature / entropy and the Newton bound`.

## Method
Using the exact 3D planar-wall entanglement entropy prefactors $c_0$ per 2-component Weyl mode from `notes/batch20/EntropyFromThePair.md`:
- `W_wilson (r = 0.5)`: $c_0 = 0.19217$ ($0.38434$ per 4-comp Dirac field)
- `W_wilson (r = 1.0)`: $c_0 = 0.10229$ ($0.20458$ per 4-comp Dirac field)
- `W_local (r = 0.0, doubled)`: $c_0 = 0.40117$ ($0.80234$ per 4-comp Dirac field)
Matching $S_{\text{ent}} = N_{\text{2comp}} c_0 (A/a^2) = S_{\text{BH}} = A / (4 l_P^2)$ gives:
$$\frac{a}{l_P} = \sqrt{4\, N_{\text{2comp}}\, c_0}, \qquad B(M) = \frac{4M}{a} \text{ (or bit equator / horizon radius in } a\text{)}.$$
Newton's-constant cube-side bound from `CRY-582` / `QUEUE.md`: $a_{\text{bound}} = 2.287\,l_P$ (and $a_{\text{axis}} = 1.1435\,l_P$).

## Predictions (Written Before Running)
1. **Benchmarks from prompt/Batch 20 (`r=0.5`):** `1` Dirac (`N_2comp = 2`) gives `a/l_P = 1.240` (inside `2.287`); `16` Weyl (`N_2comp = 16`) gives `3.507` (outside `2.287`).
2. **Actual 240-label content in Reading A and Reading B:**
   - Reading A (`3` SM generations of `16` Weyl = `48` Weyl + `12` gauge × 2 hel = `24` + `4` Higgs/2 = `74`; or minimal `45` Weyl fermions; or closed `C_1` chiral sector `128/2 = 64` Weyl pairs): `a/l_P` will be `~6.07` (`48` Weyl) to `~7.54` (`74` 2-comp) at `r=0.5` (`~4.43` to `~5.51` at `r=1.0`), ALL **outside** the `2.287 l_P` bound!
   - Reading B (all `240` E8 roots as `120` root pairs `χ`, or `240`/`248` full adjoint modes): `a/l_P ~ 9.60` (`120`) to `13.81` (`248`) at `r=0.5`, even farther **outside** `2.287 l_P`!
   - Maximum number of 2-comp fields allowed inside `a <= 2.287 l_P`: $N_{\max} = \lfloor 2.287^2 / (4 c_0) \rfloor = 6$ (`r=0.5`), $12$ (`r=1.0`), $3$ (`r=0`).

## Actual Outcomes (Plain Report)
All actual E8 / SM species counts exceed the `2.287 l_P` lattice-Newton bound across `r=0.5`, `r=1.0`, and `r=0`:
- **Benchmarks (`r=0.5`):** `1` Dirac (`2` Weyl) gives `a/l_P = 1.2399` (`True`, inside `2.287`, `B/M = 3.2261`); `16` Weyl gives `a/l_P = 3.5070` (`False`, outside).
- **Reading A (`r=0.5 / r=1.0`):** SM `45` Weyl -> `a/l_P = 5.8814 / 4.2909` (`B/M = 0.6801` at `r=0.5`); `48` Weyl -> `6.0743 / 4.4317` (`0.6585`); closed `C_1` (`64` pairs) -> `7.0140 / 5.1172` (`0.5703`); SM full `74` 2-comp -> `7.5420 / 5.5025` (`0.5304`). All **outside** `2.287 l_P`.
- **Reading B (`r=0.5 / r=1.0`):** `120` `χ`-pairs -> `9.6042 / 7.0071` (`B/M = 0.4165`); `240` roots -> `13.5825 / 9.9095` (`0.2945`); `248` adjoint -> `13.8070 / 10.0733` (`0.2897`). All **outside** `2.287 l_P`.
- **Max allowed inside `<= 2.287 l_P`:** `<= 6` 2-comp (`3` Dirac) at `r=0.5`, `<= 12` (`6` Dirac) at `r=1.0`, `<= 3` (`1` Dirac) at `r=0`.
