# run 2574: CKM, couplings and neutrino mixing from the PDG (14 Dec)

## Searched first

- Run 2568 (`particles/pdg_views.py`, `no_pdg_value()`): the PDG summary table has no row for alpha_s(M_Z), alpha(M_Z)
  or the CKM; the W and Z nodes S043, S044 were checked.
- `registry/data/pdg_summaries.csv` (2026 edition, from `fetch_pdg.py`): the CKM-bearing rows are S052 (|V_cb| times
  F(1) or G(1), and |V_cb| from B_s -> D_s* mu nu), Q007A02 (|f_LV V_tb|), and products f_+(0)|V_cd|, f_+(0)|V_cs| in
  the D nodes S031, S032, S034. The neutrino mixing (S067P12, P23, P13, DM3, DM1, DEL) was already in the table.
- `modem/test_angular_momentum.py` asserts the table has no |V_us|; `modem/test_modem.py` types 1/alpha(M_Z) = 127.951.

## Tested, and predicted

Asked: the nine |V_ij|, the Wolfenstein parameters, J, alpha_s(M_Z), 1/alpha(M_Z), the PMNS angles and splittings.
Predicted before fetching: the CKM magnitudes, Wolfenstein, J and the couplings live in the PDG's review (CKM section,
QCD section, physical constants), which the REST service does not serve; only S052 and the top's V_tb are in the tables.

## Fetched

PDG REST API (`https://pdgapi.lbl.gov/summaries/<id>`, plain GETs, edition 2026, 14 Dec 2026), at most about one
request a second (the PDG's terms ask for fewer than two a second):
- node ids S000 to S180 and Q000 to Q140 not already in the table, one by one: only S000 (gamma), S001, S002, S036
  (the three neutrinos, no properties) answer; no gluon node, no coupling, no CKM node beyond S052;
- the prefixes A, C to L, N, O, P, R, T to Z with 000 and 001: none exists (the service has S, Q, M, B only);
- `/listings/S052`, `/listings/S010`, `/listings/S013`: a node's listing carries no values (only property ids do);
- the REST documentation (`https://pdgapi.lbl.gov/doc/`): the service serves the summary tables and the listings.
- node S067 whole, every value with its comment: `registry/data/pdg_all_values.csv` (11 values), by the new
  `python3 registry/data/fetch_pdg.py --all-values` (nodes in `ALL_VALUES_NODES`, one request a second).

## Results (values as the PDG gives them)

Neutrino mixing, node S067 (`measured.pmns(ordering)`):

| quantity | id | normal ordering | inverted ordering |
|---|---|---|---|
| sin^2 theta_12 | S067P12 | 0.307 +- 0.012 (OUR AVERAGE) | same |
| sin^2 theta_23 | S067P23 | 0.533 +- 0.018 (OUR FIT) | 0.523 +0.031 -0.027 (OUR FIT) |
| sin^2 theta_13 | S067P13 | 0.0217 +- 0.0007 (OUR AVERAGE) | same |
| Delta m^2_21 | S067DM3 | (7.60 +- 0.17) E-5 eV^2 | same |
| Delta m^2_32 | S067DM1 | 0.002445 +- 0.000023 eV^2 | -0.00252 +- 0.00004 eV^2 |
| delta_CP | S067DEL | 1.21 +0.19 -0.17 pi rad | same |

CKM, `measured.ckm()` (rows u, c, t; columns d, s, b; None where the tables do not carry the magnitude on its own):

| entry | id | value |
|---|---|---|
| \|V_cb\| | S052A00 | 0.0414 +- 0.0016 (from B_s -> D_s* mu nu, OUR AVERAGE; one channel, not the PDG's global value) |
| \|V_tb\| | Q007A02 | 0.999 +- 0.017 (\|f_LV V_tb\| from single top, read with f_LV = 1) |

## Not in the PDG's REST service

|V_ud|, |V_us|, |V_ub|, |V_cd|, |V_cs|, |V_td|, |V_ts| as magnitudes (|V_cd| and |V_cs| only times f_+(0), |V_ub| not
at all), the Wolfenstein lambda, A, rho-bar, eta-bar, the Jarlskog J, alpha_s(M_Z) and alpha(M_Z) or 1/alpha(M_Z). So:
- `modem/test_angular_momentum.py::test_the_family_turn_is_a_third_of_a_turn_and_owed_a_cabibbo_reader` (the |V_us| absence) is left as it is: |V_us| is still absent.
- `modem/test_modem.py` keeps its typed 127.951: the PDG service has no alpha(M_Z) to read it from; it stays owed
  under rule 3 (a data module for the PDG review's tables, or the sqlite file, would be the source).

## Slips

- The summary table (`pdg_summaries.csv`) keeps only the PDG's FIRST value of each property. For S067P23 and S067DM1
  the first is the INVERTED mass ordering (Delta m^2_32 = -0.00252 eV^2); the normal ordering's value is the second.
  Any reader of `value('S067DM1')` gets the inverted fit silently. Fixed for the neutrino mixing by
  `values()` / `pmns(ordering)`; other nodes may carry more than one value too (not checked: a full walk is needed).
- My first reader took `value()` for every PMNS id and its test passed with the inverted values; caught by reading
  the raw JSON for Delta m^2_32's sign.
- `fetch_pdg.py`'s full walk runs six requests at a time, above the PDG's stated limit of two a second; left as it is
  (not rerun here). Its ranges start at 1, so S000 (the photon: mass and charge limits) is never fetched.

## Limits

Two of nine CKM entries, and |V_cb| from one channel only. The review's global fit is not reachable through REST.
