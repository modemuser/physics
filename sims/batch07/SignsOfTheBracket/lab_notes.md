# A2 `SignsOfTheBracket`: lab notes

## Searched first
- `.venv/bin/python scripts/registry.py find "Frenkel Kac cocycle structure constants"` and `"Frenkel Kac"`: 0 records.
- `.venv/bin/python scripts/seen.py "structure constants N(alpha, beta)"`: 0 lines holding most words.
- `.venv/bin/python scripts/registry.py find "Jacobi signs like repels unlike attracts"` and `"repels attracts"`: 0 records.
- `.venv/bin/python scripts/seen.py "wire exchange sign"`: 0 lines holding most words.
- Prior context read: `CRY-945` (run 1802, sign-free sums), `CRY-859` (run 1791, $i^2 = -1$ sign in electrostatic turn), `CRY-644` (run 1670, Frenkel-Kac cocycle on 12 neutral Higgs roots).
- Free name check (`ls`): `sims/batch7/SignsOfTheBracket` and `notes/batch7/SignsOfTheBracket.md` did not exist.

## What is tested and why
1. Fix E8's structure constants $N(\alpha, \beta) \in \{0, \pm 1\}$ via the $\mathbb{Z}$-bilinear form $B(\alpha, \beta) = \sum_{i>j} \alpha_i C_{ij} \beta_j + \sum_i \alpha_i \beta_i \pmod 2$, $\varepsilon(\alpha, \beta) = (-1)^{B(\alpha,\beta)}$, with the compact real-form negative-root sign flip $E_\alpha = \sigma(\alpha) E^{\text{FK}}_\alpha$ ($\sigma(\alpha) = +1$ for $\alpha > 0$, $-1$ for $\alpha < 0$) so that $[E_\alpha, E_{-\alpha}] = +H_\alpha$ and $E_\alpha^\dagger = E_{-\alpha}$.
2. Exhaustively verify the Jacobi identity on ALL non-trivial triples of the 248-dimensional E8 Lie algebra (all root triples with at least one nonzero nested bracket, all Cartan-root triples, and all triples inside the electron and muon families), plus Killing invariance $\langle [X,Y], Z\rangle + \langle Y, [X,Z]\rangle = 0$.
3. **(a)** Tabulate $\langle \alpha, \beta \rangle$ split into `(photon, Z, colour, room)` for $\alpha \in \{e_L[1], e^c[1], -e^c[1]\}$ against all 64 members of $M_+$ and all 64 of $M_-$.
4. **(b)** Compute the wire-exchange amplitude for $e^- e^-$ vs $e^- e^+$ and test whether the Lie algebra alone determines repulsion vs attraction.
5. **(c)** Tabulate root exchanges ($W = \pm n_2$, gluons, 12 room carriers, 12 neutral Higgs roots) across matter pairs, with exact signed products $N(\alpha, \gamma) N(\beta, -\gamma)$ and gauge-invariance check under root phase rescalings.

## Predictions (written BEFORE running)
- **P1 (Jacobi & invariance):** With the compact sign flip $\sigma(\alpha)$, $[E_\alpha, E_{-\alpha}] = +H_\alpha$ holds for all 240 roots and the Jacobi identity holds with 0 failures across all non-trivial triples in E8 as well as Killing invariance $\langle [X,Y], Z\rangle + \langle Y, [X,Z]\rangle = 0$.
- **P2 (Pairings):** $\langle e_L[1], e_L[1]\rangle = 2 = \frac{3}{4} + \frac{1}{20} + 0 + \frac{6}{5}$ and $\langle e_L[1], e_L[j]\rangle = 1 = \frac{3}{4} + \frac{1}{20} + 0 + \frac{1}{5}$ for $j \in \{2,3,4\}$. For $e^c[1]$, $\langle e_L[1], e^c[1]\rangle = 0 = -\frac{3}{4} + \frac{3}{20} + 0 + \frac{3}{5}$.
- **P3 (Sign of exchange):** The wire-exchange amplitude for $e^- e^-$ (`+2` total, `+3/4` photon) and $e^- e^+$ (`-2` total, `-3/4` photon for $-e_L[1]$) have **exact opposite sign**. However, the algebra alone fixes only this *relative* sign: whether $+2$ is repulsive or attractive depends on the propagator / Hamiltonian convention.
- **P4 (Root exchanges):** Elastic $u$-channel exchanges like $e_L + \nu_L \to \nu_L + e_L$ via $W = n_2$ have a phase-invariant product $N(e_L, n_2)\,N(\nu_L, -n_2) = \pm 1$.

## Results (`sims/batch7/SignsOfTheBracket/run.py`, `results.json`)
- **Exhaustive Jacobi & invariance (exact integers):**
  - Antisymmetry `N(a, b) = -N(b, a)`: `True`.
  - Cartan-root triples `(H_i, E_a, E_b)`: `109,440` checks, `0` failures.
  - All non-trivial root triples (covering all cyclic orbits of `(a+b in Phi U {0}) and (a+b+c in Phi U {0})`): `823,680` checks, `0` failures.
  - Family subset (32 roots: electron+muon families, $W$, neutral Higgs, room): `32,768` triples, `0` failures.
  - Killing invariance `N(a, b) + N(a, -a-b) = 0`: `13,440` checks, `0` failures.
- **(a) Wire-exchange pairings $\langle \alpha, \beta \rangle$ (exact Fractions):**
  - All 64 members of $M_+$ and representative $M_-$ leptons tabulated in `results.json`.
  - Every member of copies 2, 3, and 4 has the exact same `(photon, Z, colour)` pairing as copy 1, with `room` (and `total`) shifted by `-1` (verified across all 16 members $\times$ 3 copies = `True`).
  - Highlight: `e_L[1]` with `e_L[1]` gives `2 = 3/4 + 1/20 + 0 + 6/5`; with `e_L[j]` ($j\ne 1$) gives `1 = 3/4 + 1/20 + 0 + 1/5`; with `-e^c[1]` ($e_R[1]$) gives `0 = 3/4 - 3/20 + 0 - 3/5`; with `-e_L[1]` gives `-2 = -3/4 - 1/20 - 0 - 6/5`; with `e^c[1]` gives `0 = -3/4 + 3/20 + 0 + 3/5`.
- **(b) Like vs unlike sign:**
  - `e_L[1] + e_L[1]` (`+2` total, `+3/4` photon) and `e_L[1] + (-e_L[1])` (`-2` total, `-3/4` photon) have exact opposite sign; `e_L[1] + (-e^c[1])` vs `e_L[1] + e^c[1]` also flip sign (`+3/4` vs `-3/4` photon, `-3/20` vs `+3/20` Z, `-3/5` vs `+3/5` room, `0` total).
  - Does the algebra ALONE say like repels and unlike attracts? **No — it fixes only the relative sign (opposite).** In a standard Hamiltonian $H = H_0 + g H_v$ with positive-energy Hermitian carrier emission/absorption, second-order perturbation theory gives $\Delta E^{(2)} = -\sum |\langle n|H_v|i\rangle|^2/\Delta E < 0$ for like charges (attractive, as for scalar exchange), whereas Coulomb repulsion requires either the Gauss-law / $A_0$ negative-metric sign (as `CRY-859`'s $i^2 = -1$ turn) or a positive contact term $+g^2 J\cdot J$.
- **(c) Root exchanges (exact):**
  - `W: e_L[1] + nu_L[1] -> nu_L[1] + e_L[1]` ($\gamma = n_2$): $N = (+1)(+1) = +1$.
  - `W: u_L[1] + d_L[1] -> d_L[1] + u_L[1]` ($\gamma = -n_2$): $N = (-1)(-1) = +1$.
  - `W: e^c[1], nu^c[1]`: $0$ (inert).
  - `Room c_12: e_L[1] + mu_L[2] -> mu_L[2] + e_L[1]`: $(+1)(+1) = +1$.
  - `Gluon: u_L(c0) + u_L(c1) -> u_L(c1) + u_L(c0)`: $(-1)(-1) = +1$.
  - Over all $64 \times 64$ pairs in $M_+ \times M_+$, carrier exchange counts: `512` W, `1536` gluon, `3072` room, `3072` leptoquark, `6144` Higgs `(10,6)`, `14336` other triplet/10-6. All elastic swap products equal $+1$ identically and are invariant under root-phase rescalings $E_\rho \to \eta_\rho E_\rho$ ($\eta_{-\rho} = \eta_\rho^{-1}$).

## Slips and fixes
- First run of `run.py` had a `NameError` (`eC2` undefined). Second run tested `+n_2` instead of `-n_2` for `u_L[1] + d_L[1]` (missing that $u_L$ has $2T_3 = +1$ and $d_L$ has $2T_3 = -1$). Fixed to `-n_2`; third run clean.

## Limits
- Exploration only (lead, not a result).
- Choice of cocycle signs $N(\alpha, \beta)$ is a basis convention; only phase-invariant combinations (such as elastic swap products and Cartan pairings $\langle\alpha,\beta\rangle$) are basis-independent.
