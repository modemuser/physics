# Visuals: what was dropped, and why

Read before bringing an old piece back. Each was in the old slideshow (16 Dec, gone through piece by piece).

| Piece (old scene) | Why it is out |
|---|---|
| Row of seven (the Row 7 tab of space-time) | "Row 7 doesn't work." The tab is cut from the space-time piece. |
| Three views (three-views) | "The 3 views, it's not how I imagine it." |
| A root on its coil (nine-holons, eighth in the old route) | "It looks cool, but what is it? I think it's wrong by now." |
| Nesting (nesting) | "The nesting, I think it's also wrong by now." |
| Places (places) | "Places, I think it's also been superseded." |
| Four waves (four-waves) | The same four-wave synthesis as the modem's counted side, which the modem page carries. |
| The quantum walk with the row of seven (quantum-walk) | Not in the old slideshow; its row of seven is the broken one. The walks stay in the space-time piece. |
| The hop on the screen (engine) | "One page needs a local server. So yeah, meh." Without the server only two of its fourteen scenes ran; not worth keeping. |

## 18 Dec: one page, no frames

The owner, 18 Dec: "remove the iframe thingies and have one visuals page that is coherent, that shows you everything";
"don't just blindly import all the iframe thingies. Because there are links in there and buttons and its own speed
thing". Visuals is now one page (visuals/modem/build.py, run by tools/build_visuals.py). The scene folders
(visuals/scenes/) and their library (visuals/lib/) are removed; none of the page's panels reads their data, which was
frozen JSON. What was kept is rebuilt as a panel on the page's one clock and chosen particle, its numbers from the package:

| Piece (old scene) | What became of it |
|---|---|
| The tick (tick): the Coxeter plane | Rebuilt: the panel "The Coxeter plane" right after the console, with the rings of 2, 3 and 5 turning at once. |
| The tick (tick): the coil and the 30 bits | Rebuilt: the panel "The coil" after it (the chronon's ring as a phase, its climb up the stack, the day's bits as beads). The table of numbers, the filter pills and the buttons are dropped. |
| Spacetime (space-time): the walks | Rebuilt: the panel "The walk" in the spacetime layer, the Weyl walk on the body-centred cube from physics.observer.quantum.walk. The V* and Dirac walks, the cube and storeys tabs and the split buttons are dropped. |
| Stages (stages) | Rebuilt: the layer "The stages", from physics.observer.spacetime.higher, with the old scene's 3D view of our space back (18 Dec: "the old one was clearly better"): the tetrahedron of our links, the shared sheet, line or point and B's body moving at the package's speeds, turning a little each tick. The five kinds come in turn, one a tick of the page's one clock, so the page's Speed sets the pace (18 Dec: "the same speed as everything on the page, so you can use the speed slider"); the old scene's table of the seventy by kind is back, each stage a chip of little dots. Dropped: the time view (18 Dec: "what is it even? What does it mean? So just remove it"), the grid of seventy coloured cells (the table replaces it), the pick A / pick B, swap and cycle buttons, the scene's own speed slider, the tables of numbers (the read-out line gives the shown stage's) and the root-crossing table. |
| The sixteen (sixteen) | Dropped: "not super useful" (the owner, 18 Dec). |
| The nuclear chart (nuclear-chart) | Dropped: "not super useful" (the owner, 18 Dec). The chart against IAEA lives on Status, status/iaea.html. |
| The elements (elements) | Dropped: "not super useful" (the owner, 18 Dec). The elements against NIST live on Status, status/nist.html. |
| The modem's own page (visuals/modem.html) | It is the page: site/visuals/index.html. |
| The frames (iframes) of the old index | Dropped: no frame anywhere under site/visuals. |

No old address is redirected: rule 11 (no redirects while we build; only addresses given in correspondence stay alive),
and no visuals address was ever published (none is in registry/urls.json).
