# Predictions for B2: The E8 part of a body

Written BEFORE `run.py` or any execution.

1. **Full E12 vector `V = Σ_{i=0}^3 (α_i + f_i n_i)`:**
   - Since `α_i ∈ E_8` and `n_i ∈ E_8^⊥`, `⟨V, V⟩_{E12} = ⟨Σ α_i, Σ α_i⟩_{E8} + ⟨Σ f_i n_i, Σ f_i n_i⟩_{links}`.
   - Wait: each individual frame `α_i + f_i n_i` has `⟨α_i + f_i n_i, α_i + f_i n_i⟩ = ⟨α_i, α_i⟩ + 0 = 2` (it is a root of `E_9` / `E_{12}`? Wait: `n_1 = -δ`, `n_i = -δ - a_{10} - ...`, wait: `⟨n_i, n_j⟩ = -1`, so `⟨f_i n_i, f_i n_i⟩ = 0`!).
   - When summed over `i = 0..3`:
     - The E8 part `|Σ α_i|^2` is ALWAYS `≥ 0`! In fact, in `A1` we already saw `|Σ α_i|^2 ∈ {0, 16, 20, 32, ...}`! Wait: for a 4-cycle `α_0, α_1, α_2, α_3` of `C_4`, what can `|Σ α_i|^2` be? `0` (if `Σ α_i = 0`), `16`, `20`, `32`!
     - The link part `⟨v, v⟩_{links} = -m_{link}^2` is `≤ 0` for time-like frames (down to `-238`), or `+2` for space-like frames.
2. **Is the body time-like as a whole (`⟨V, V⟩_{E12} < 0`)?**
   - Only when `m_{link}^2 > |Σ α_i|^2`! For example, when `m_{link}^2 = 238` and `|Σ α_i|^2 = 32` (or `20`), `⟨V, V⟩_{E12} = 32 - 238 = -206 < 0` (time-like!). When `m_{link}^2 = 22` and `|Σ α_i|^2 = 20` or `32`, `⟨V, V⟩` can be `> 0` (space-like) or `< 0`! Thus `|Σ α_i|^2` shifts `m^2` by `0` to `32`, turning some borderline time-like link frames (`m_{link}^2 = 22`) space-like as full E12 vectors!
3. **Which part carries `m^2`?**
   - The **link part** carries the bulk negative contribution `-⟨v, v⟩` (up to `238`), while the **E8 part** is strictly non-negative (`≥ 0`) and reduces `-⟨V, V⟩_{E12}` relative to `-⟨v, v⟩`. Moreover, for the 128 `OL` matter roots, `|Σ α_i|^2` may vary with colour/kind — let's check whether `⟨V, V⟩_{E12}` is constant across generations or separates them!
