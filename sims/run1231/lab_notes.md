# Run 1231: the ten numbers on the wires: are the squares and the time–space products kept?

Lean: `TopDown/Einstein/TenOnWires.lean`.

**Searched first.** `EnergyMomentumKept` (the field's stress in space and time from products of two slopes, kept; smooth), `TenPotentialsStress`, `OneRuleForTen` (the ten from pairs of four lines), `TenCountsAsLinks`, `LinkMeeting`. Nothing on wires at a place, nothing on the flow of squares through a place.

**Tested.** A lump on the links with more going one way; four links and eight; widths 3 and 6. At each tick: the total of the squares; the total over places of (sum of what arrives) × (what arrives counted with its direction of travel): the time wire times a space wire; the lump's middle.

**Predicted before.** Squares kept to rounding. The time–space total kept only nearly, better for the broader lump; unsure.

**Results.**
- Squares: kept to rounding (2e-16) on both nets.
- The time–space total is NOT kept, and not nearly: it dies away smoothly (width 6, four links: 1.56, 1.51, 1.40, 1.27, 1.12, 0.94, 0.78, 0.61, 0.46, 0.32, … 0.06 over the squares). **Prediction failed.**
- It is, tick by tick, twice the speed of the lump's middle (0.76, 0.75, 0.64, 0.63, 0.49, …), as `flow_of_squares_is_time_space` says it must be.
- One corrected go (my lump, not the question): only forward-going amounts: 1.95 dying away the same way (width 6), more slowly for width 10 (1.98 to 0.50 in 16 ticks). A lump with nothing going one way: nothing, throughout.
- Four and eight links alike (eight: every figure twice the four's).

**Reading (mine, not checked).** Amounts on links hold more than the wave. By hand, the sum of what arrives at a place obeys the field's rule in time by itself; whatever on the links has sum nothing at every place only goes back and forth in place. A lump put on the links by hand has much of that, so its middle stops. So the flow of squares is not a kept momentum for such lumps. Whether it is for a field laid down by its own rule is open, and by the rule "numbers then proof" it goes to Lean, not to another run.

**Consequence for the ten.** The four exact ones (squares, their flow) are exact as statements at a place and a tick. They are not yet the smooth stress: that is made of the field's slopes, and the sum wire is the field itself.

**Slips.** The first figures printed ("swings by 1.9 of its mean", "drifts −0.05 a tick over 40 ticks") were a dying-away read as a swing, and a lump that had wrapped round the box of 56 by tick 40; the series of 16 ticks is the result. The lump at rest with width 10 shows the box too (its middle creeps to −0.24).

**Limits.** One box; lumps put in by hand; no body; nothing here tests the six space–space products.
