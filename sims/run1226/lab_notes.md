# Run 1226: drag or inertia?



**Searched first.** Nothing on a pushed body coasting, on drag, or on nets with defects.

**Tested.** A body given a push, no field, clock one everywhere: does it keep its speed? Lattice; lattice with 5% and with 20% of its links taken out; the liquid net.

**Predicted before.** Lattice holds; the liquid net and the lattices with holes slow the body (drag); squares kept.

**Results.**
- Squares kept to 1e-14 on all four.
- **The speed holds on all four. No drag. My prediction FAILED.** Share of the first stretch: lattice 0.85, 0.97, 0.88, 0.93; 5% out the same to three figures; 20% out 0.83, 0.97, 0.88, 0.93; liquid 0.78, 0.91, 0.82, 0.83, 0.88, 0.78, 0.86 over 160 ticks, no downward trend. The wobble is the same on all and comes from my starting packet, which is not one pure wave.
- With 20% of the links out the body is 9% slower for the same push: the net changes how heavy the body is, not whether it keeps going.
- Speed across: nothing on the lattice, under 1% elsewhere.

**So last turn's reading is wrong** ("a frozen random net need not keep momentum; it is a medium"). A net with no sameness at all lets a pushed body coast.

**Then why the lag in run 1224 and the wandering in run 1225?** A look at the field a heavy body lays down (`lumps.py`): at one distance from it the field is uneven on the liquid net: the spread within a shell is 0.6 of what the pull changes the field over one spacing, against 0.25–0.30 on the lattice (which is just the shell's thickness). Not tied to how many links a place has. So what is rough is the FIELD on the random net, as I measure places, not the net's way of carrying a body. Whether the roughness is real or comes from my taking the random positions as the net's own distances is not settled.

**Slip.** First go: lattice in a box of 48; the packet's tails crossed the edge and my measure of its middle jumped: the speed seemed to die and turn back (`log_first_go_lattice_box_too_small.txt`). Box 88 in the result.
