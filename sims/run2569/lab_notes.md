# Run 2569: the units frame says "axes" and "corners", not "links" and "half links"

The word "link" had two meanings in the package. One is the net's link (the walk at E12, one link a step, the eight
links of a place, `modem/links.py`, the links in `quantum/`, `light/`, `atoms/walkers/`); it stays everywhere. The other
came with the units frame (runs 2545 to 2548, 2557, 2561, 2565): the four base directions T, L, M, Theta were "the
links" and the sixteen (+-1/2)^4 "the half links". That use goes: they are now the axes and the corners.

The geometry behind the new words, now a test. Take the tesseract [-1/2, 1/2]^4. A k-dimensional part is free in k
coordinates and fixed at +-1/2 in the other 4 - k, so its centre has k zeros. Then

| part of the tesseract | count | twice its centre is |
|---|---|---|
| cell centres +-(1/2) e_i (its cubes) | 8 | the axes +-e_i |
| face centres (its squares) | 24 | D4's roots +-e_i +- e_j, the constants' roots |
| edge midpoints | 32 | the shell \|v\|^2 = 3, where momentum (-1, 1, 1, 0) sits |
| vertices (+-1/2)^4 | 16 | (once, not twice) the even and odd corners |

## Searched first
- `registry.py find tesseract cell centres`: no record. `seen.py tesseract corners axes`: only net records (CRY-1620,
  CRY-543, CRY-673 speak of the net's four links) and an old-map gate record; nothing on the tesseract's parts.
- New relative to runs 2561 and 2565 (the rotation sheet, the tesseract's rhyme with E8): the four parts of the
  tesseract named and tested against the frame's own sets (`units.shortest_classes`, `units.lattice_roots`, the
  momentum row), and the frame's words cleared of the net's word.

## Renamed (counts are replacements per file)
| file | count | what |
|---|---|---|
| `physics/units.py` | 30 | `LINKS` -> `AXES`, `over_links` -> `over_axes`, `NOT_LINKS` -> `NOT_AXES`, `to_standard(link)` -> `to_standard(axis)`, `shortest_classes()` keys "links", "even halves", "odd halves" -> "axes", "even corners", "odd corners"; the module docstring says once that the axes are twice the tesseract's cell centres |
| `physics/si.py` | 13 | `in_si(link)` -> `in_si(axis)`; "over the links" -> "over the axes" in docstrings and in `convert`'s error message |
| `physics/cube.py` | 15 | `LINKS` -> `FRAME_AXES`, `ON_LINKS` -> `ON_FRAME_AXES`, `over_links` -> `over_axes`, `place_on_links` -> `place_on_axes`, "doubled link" -> "doubled axis" (`cube.AXES` already names the switches hbar, G, k_B, hence `FRAME_AXES`; a comment says which is which) |
| `physics/unskew.py` | 9 | "the links' frame" -> "the axes' frame", `U.over_axes` |
| `physics/rotation_sheet.py` | 55 | `LINK_NAME` -> `AXIS_NAME`, `LINK_TEX` -> `AXIS_TEX`, point kind "link" -> "axis", `_not_links` -> `_not_axes`, row group "the links" -> "the axes", "The world in links" -> "The world in Planck units", the four `test_*_in_links` names -> `test_*_in_planck_units`; page text |
| `physics/views_sheet.py` | 2 | "the rotation sheet's half links" -> "the rotation sheet's corners" |
| `physics/sides.py` | 1 | the comment on `physics.units` |
| `tools/hypercube.py` | 46 | `LINK_SYMBOL` -> `AXIS_SYMBOL`, point kind "link" -> "axis" (JSON, JS, CSS `--link` -> `--axis`, layer and key), `si.AXES`, `cube.over_axes`, `cube.place_on_axes`; page text |
| `tools/rotation_sheet.py` | 2 | docstring, printout |
| `tools/cheatsheet_unskewed.py` | 1 | docstring |
| `tests/test_rotation_sheet.py` | 38 | as the module; tests renamed: `test_the_figure_has_the_roots_the_axes_and_the_corners`, `test_the_page_says_what_is_not_an_axis_and_compiles_to_one_page`, `test_the_world_in_planck_units_is_measured_over_planck_sizes`, `test_masses_in_planck_units`, `test_gravity_in_planck_units`, `test_charge_in_planck_units`, `test_cosmos_in_planck_units`, `test_the_corners_are_a_tesseract_and_e8_is_built_the_same_way_one_level_up` |
| `tests/test_si.py` | 21 | tests renamed: `test_the_axes_rotated_into_the_standard_view_are_the_planck_units`, `test_the_derived_units_over_the_axes_charge_from_coulomb`, `test_convert_refuses_units_of_different_axes`, `test_every_named_energy_is_over_the_joules_axes` |
| `tests/test_hypercube_page.py` | 12 | `test_corners_axes_roots_and_edges_are_the_packages` |
| `tests/test_cube.py` | 8 | `C.over_axes`, `C.place_on_axes`, "doubled axis" |
| `tests/test_unskew.py` | 4 | `test_the_concept_rows_sit_on_the_axes` |
| `tests/test_views_sheet.py` | 2 | `test_sixteen_corners_a_tesseract_the_machine_at_the_top_and_the_shape_of_the_rotation_corners` |

259 replacements in 16 files. No deprecated alias: every importer was renamed (`units.LINKS` had importers only in
`rotation_sheet.py`, `tools/hypercube.py` through `si`, and the tests).

## Kept as the net's meaning (in the frame's files)
- `physics/machine_sheet.py`: 71 `test_the_diagram_with_ones_on_its_links` (the Coxeter diagram's links, a test name
  elsewhere); 112 "the charge on four links" (E12's screen, `modem.screen.charge_image`); 113 "the tick onto a link"
  (`modem.links.link`); 139, 140 "unlinked turns", "linked turns" (nodes joined in the diagram); 164 "one link a step";
  203 "four null links"; 206 "four null links" (E12's space-time); 207 "eight null links" (E16).
- `physics/cheatsheet.py`: 23 "E12: the four null links"; 56 "one link; parity"; 70 "tick onto link"; 83 "the tick's
  link"; 177, 178, 420 "on four links" and the test name `..._four_link_screen`; 254 "light: one link a tick"; 267
  "its charges as a point on the links" (the screen's links); 702, 708 "four null links", "eight null links"; 817 "one
  link a step"; 1206 "$c$ a move on the four links" (the place c on E12's links). Lines 375 and 1217 use "links" as a
  verb (a constant links concept rows).
- `tests/test_cheatsheet.py` 99 "one link a step"; `tests/test_hypercube_page.py` 105 the HTML tag `<link`, 117
  `unlink()`.
- `tests/test_numbers.py` 16 "the four links" in the list of allowed counts: E12's four links, the net.
- Outside the frame, the grep for "in links" still finds two docstrings of the net, `atoms/targets.py` 101 ("powers of
  phi in links") and `atoms/walkers/cloud.py` 11 ("positions are in links": the net's link as the unit of length), and
  Python loops `for ... in links` / `in LINKS[...]` over the net's links (`stack/frame.py`, `spacetime/__init__.py`,
  `quantum/exchange.py`, `tests/particles/test_goldstones.py`, `tools/site_common.py`). All kept.
- Every `LINKS` left in `physics/` and `tools/` is the net's: `spacetime.net.LINKS` (eight links of a place),
  `spacetime.durations.LINKS` and `modem.durations.LINKS` (E12's four), `modem.screen.LINKS`, `stack.frame.LINKS`,
  `modem.modem.SCREEN_LINKS`, the test's `MIRROR_LINKS`, and the run printouts of `atoms/walkers/feynman_kac.py`.
- Old lab notes (`sims/run2565/lab_notes.md` and earlier) keep their words: they are the record of those runs.

## The geometry test
`tests/test_rotation_sheet.py::test_axes_roots_momentum_and_corners_are_the_tesseracts_cells_faces_edges_and_vertices`
builds the tesseract from its 16 vertices (+-1/2)^4 alone: for each k it takes every set of 4 - k fixed coordinates
and signs, collects the 2^k vertices that agree there, and takes their mean. It checks the counts 8, 24, 32, 16; twice
the cell centres equal `units.shortest_classes()["axes"]`; twice the face centres equal `units.lattice_roots()`; the
momentum row of the rotation table is (-1, 1, 1, 0) and lies among twice the edge midpoints, which are all 32 vectors
of {-1, 0, 1}^4 with |v|^2 = 3; the vertices are the even and odd corners together; and the new
`rotation_sheet.tesseract()` (the centres by the rule "k zeros") gives the same four sets. It is green.

## The sheets
- Rotation sheet: title "The rotation sheet: the axes and SI"; the opening line says the axes are twice the centres of
  the tesseract's eight cubic cells; the legend says axes and corners; a new reading note: "The tesseract
  [-1/2, 1/2]^4, part by part: twice its 8 cell centres are the axes, twice its 24 face centres the constants' roots,
  twice its 32 edge midpoints the shell |v|^2 = 3 (momentum (-1, 1, 1, 0)), and its 16 vertices the corners", its
  counts and the momentum vector read from the code; "The world in Planck units" for the second table.
- Hypercube page: "axes", the points of kind "axis", the corners (+-1, +-1, +-1, +-1) as twice the corners (+-1/2)^4.
- Views sheet: the one note.
- Rebuilt: `sheets/rotation.pdf` (and `.tex`), `sheets/views.pdf` (and `.tex`), `sheets/machine.pdf` (text unchanged),
  `sheets/hypercube.html`, then `sheets/cheatsheet-unskewed.pdf` bound. The cheat sheet's text did not change, so it
  was not rebuilt. Page counts kept: rotation 1, views 1, machine 2, bound 4.

## Tests
Run, each green: `test_si` (12), `test_cube` (5), `test_unskew` (12), `test_views_sheet` (12), `test_hypercube_page`
(5), `test_rotation_sheet` (16, with the new one; the page compiled to one A3 page), and the guards `test_sides`,
`test_config`, `test_numbers` (no module's count of bare numbers moved).

## Slips
- The tesseract note as a small table pushed the world table onto a second page. As one sentence it still did, by
  about two lines (the page was full before). The main table's row stretch went from 1.08 to 1.0 to keep one page.
- A replacement in `physics/sides.py` left a double space in the comment; fixed.
- The geometry test was written after `rotation_sheet.tesseract()` and the renamed keys were in place, so it was not
  seen red first (rule 5). Before the change it could not have passed (no `tesseract`, no "axes" key), but that run
  was not made.
