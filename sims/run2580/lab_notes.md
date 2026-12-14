# run 2580: the PDG review's CKM, couplings and weak angle, read from the 2024 Review (15 Dec)

## Searched first

- Run 2574 (`particles/measured.py`, CRY-NEW-389): the PDG's REST service and its summary tables carry only |V_cb|
  (S052, one channel) and |V_tb| (Q007A02); the other seven magnitudes, the Wolfenstein parameters, J, alpha_s(M_Z)
  and alpha(M_Z) are in the review, which the service does not serve.
- Run 2568 (`particles/pdg_views.py`, `no_pdg_value()`): alpha_s(M_Z) and alpha(M_Z) are predicted but have no row.
- `modem/test_modem.py::test_the_fine_structure_constant_through_the_modem` typed 1/alpha(M_Z) = 127.951 ("from
  memory"); `modem/test_angular_momentum.py` asserted that the table has no |V_us|.

## Tested, and predicted

Asked: the CKM review's nine fitted |V_ij|, lambda, A, rho-bar, eta-bar, J; the direct |V_ij|; alpha_s(M_Z) (QCD
review); 1/alpha(M_Z) and sin^2 theta_W in their schemes and G_F (electroweak review). Predicted: the fit's rows and
columns add to one within their errors (the fit imposes unitarity); lambda is the fit's |V_us|; the direct first row
falls short of one (the review's own remark); 127.951 is an MS-bar value of an earlier edition.

## Source and method

The 2024 Review of Particle Physics (Particle Data Group, Phys. Rev. D 110, 030001), the review's text (pdftotext
-layout), each value checked against its PDF page with `pdftotext -f N -l N -raw` (the printed page number is the PDF
page number). No download. Written by hand into `registry/data/pdg_review_2024.csv`: one row a number, the digits as
printed with the printed power of ten, both errors, the review, section, equation, page and the sentence (`where`).
Readers in `particles/measured.py`: `review_rows()`, `review_row(name)`, `review(name) -> Measured`,
`ckm_review('fit' | 'direct') -> 3 x 3`.

## Results (values as printed)

CKM review (sec. 12), global fit in the Standard Model (sec. 12.4, p. 275), eq. (12.27):

| | d | s | b |
|---|---|---|---|
| u | 0.97435 +- 0.00016 | 0.22501 +- 0.00068 | 0.003732 +0.000090 -0.000085 |
| c | 0.22487 +- 0.00068 | 0.97349 +- 0.00016 | 0.04183 +0.00079 -0.00069 |
| t | 0.00858 +0.00019 -0.00017 | 0.04111 +0.00077 -0.00068 | 0.999118 +0.000029 -0.000034 |

Wolfenstein (12.26), p. 275: lambda = 0.22501 +- 0.00068, A = 0.826 +0.016 -0.015, rho-bar = 0.1591 +- 0.0094,
eta-bar = 0.3523 +0.0073 -0.0071; J = 3.12 +0.13 -0.12 x 10^-5; delta = 1.147 +- 0.026 (12.28; no unit printed,
radians).

Direct determinations (sec. 12.2): |V_ud| = 0.97367 +- 0.00032 (12.7, p. 270); |V_us| = 0.22431 +- 0.00085 (12.8,
p. 271); |V_cd| = 0.221 +- 0.004 (12.9, p. 271); |V_cs| = 0.975 +- 0.006 (12.10, p. 271); |V_cb| = (41.1 +- 1.2) x 10^-3
(12.11, p. 272); |V_ub| = (3.82 +- 0.20) x 10^-3 (12.12, p. 272); |V_td| = (8.6 +- 0.2) x 10^-3 and |V_ts| =
(41.5 +- 0.9) x 10^-3 (12.13, p. 272); |V_tb| = 1.010 +- 0.027 (12.15, p. 273). The review's unitarity sums from them
(p. 275): first row 0.9984 +- 0.0007, second row 1.001 +- 0.012, first column 0.9971 +- 0.0020, second column
1.003 +- 0.012.

QCD review (sec. 9.4.8, p. 172), eq. (9.25): alpha_s(M_Z^2) = 0.1180 +- 0.0009, labelled "PDG 2023 average" in the
2024 edition.

Electroweak review (sec. 10): G_F = 1.1663788(6) x 10^-5 GeV^-2 (10.8, p. 186); MS-bar 1/alpha-hat^(5)(M_Z) =
127.930 +- 0.008 (sec. 10.2.2, p. 186, with alpha_s(M_Z) = 0.1187 +- 0.0017); the on-shell hadronic part
Delta alpha_had^(5)(M_Z) = 0.02783 +- 0.00006 (p. 186); Delta alpha-hat(M_Z) - Delta alpha(M_Z) = 0.007122(2)(5)
(10.13, p. 186; the two errors put in quadrature in the table, 0.0000054); Table 10.2 (p. 188): MS-bar s-hat_Z^2 =
0.23129 +- 0.00004, on-shell s_W^2 = 0.22348 +- 0.00010, effective leptonic s-bar_l^2 = 0.23161 +- 0.00004; Table 10.8
(p. 200), all data: alpha_s(M_Z) = 0.1187(17).

Also taken: the review of grand unified theories (sec. 93.5, p. 1122) quotes, as MS-bar inputs from the 2022 edition
(its ref. [64]), alpha_EM^-1(m_Z) = 127.951 +- 0.009 (93.4) and sin^2 theta_W(m_Z) = 0.23122 +- 0.00004 (93.5); the Z
boson review (p. 819) gives the on-shell alpha^(5)(M_Z) = 1/128.877 +- 0.090 that the LEP line-shape fits took as input.

## Cross-checks (tests in `tests/particles/test_measured.py`, all pass)

- The fit's three rows and three columns add to one within the error carried from the magnitudes (the first row to
  about 1e-6, the carried error about 4e-4).
- The direct magnitudes reproduce the review's four unitarity sums within their stated errors; the first row falls
  short of one by 2.3 of its errors, as the review says.
- lambda = |V_us|/sqrt(|V_ud|^2 + |V_us|^2) from the fit is the fit's lambda within its error; the direct |V_us| agrees
  with lambda within the two errors in quadrature (0.6 of it).
- The four Wolfenstein parameters through (12.4) and (12.3) rebuild all nine fitted magnitudes, each within 0.02 of
  its error; J from the rebuilt matrix 3.116 x 10^-5 against 3.12; delta 1.1472 against 1.147.
- G_F agrees with CODATA's within the errors; the world-average alpha_s and the electroweak fit's agree within the
  errors; 1/alpha-hat(M_Z) + (Delta alpha-hat - Delta alpha)/alpha(0) = 128.906, the on-shell value, within the LEP
  input's error (0.03 of 0.090).

## Which 1/alpha(M_Z) test_modem uses

Its use is the MS-bar coupling at M_Z set against the hinge's 1/128 (the on-shell value is about one unit higher,
128.9). 127.951 is exactly the 2022 edition's MS-bar value, which the 2024 Review prints in its GUT review (93.4).
test_modem now reads that row, `review('inverse_alpha_msbar_mz_2022')`; its assertions are unchanged. The 2024
electroweak review's own MS-bar value, 127.930 +- 0.008, would move u^2 at M_Z from 0.062141 to 0.061987 and the miss
of 128 from 0.038 to 0.055 per cent: both pinned bounds in the test (1e-6 on u^2, 4e-4 on the miss) would fail. Moving
the test to the current value is a choice left open; it changes two pinned numbers, not the law.

## The |V_us| guide (test_angular_momentum)

E8's smallest turn, the Coxeter element's thirtieth of a turn: sin(2 pi/30) = 0.20791. The fit's |V_us| = 0.22501:
the sine lies 7.6 per cent below it, about 25 of the fit's errors (7.3 per cent below the direct |V_us|). A third of a
turn, sin(2 pi/3) = 0.866, is almost four times |V_us|. The test now reads |V_us| and asserts the miss lies between a
twentieth and a tenth and is more than ten errors away: a guide to where the Cabibbo angle sits, not a match. The test
was renamed `test_the_family_turn_is_a_third_of_a_turn_and_the_smallest_turn_guides_to_cabibbo` (it was
`..._and_owed_a_cabibbo_reader`).

## What the review did not give

- An on-shell 1/alpha(M_Z) of the 2024 fit as a number: the electroweak review gives the MS-bar value and the
  hadronic shift; the on-shell value above is built from its two numbers (and the Z boson review's LEP input is a
  historical fit input, not a 2024 value).
- J and delta carry no equation number of their own (J is in the sentence after (12.27)); delta has no printed unit.

## Not changed

`particles/pdg_views.py`: its `MISSING_REASON` entries are masses and the neutrino angles, none of which the review
table adds, so none was updated. `no_pdg_value()` (alpha_s at the hinge and at the meeting, alpha_em at the hinge) can
now meet the review's alpha_s(M_Z) and 1/alpha(M_Z): adding those rows is left for a later run (no rows added here).
For the record, the predictions there: alpha_s = 1/10 at the hinge against 0.1180; the alpha_1 = alpha_2 meeting gives
0.0675; alpha_em = 1/128 at the hinge against the MS-bar 1/127.930.

## Slips

- First wrote the Review's lead author into the reader's docstring; removed (no personal names in tracked files).
- `tests/test_sides.py` fails on `particles/quark_colour.py` (imports of codata, unification, hand_pairing,
  quark_angle), a module of the other piece of work in this tree, not of this run; this run adds no import.
