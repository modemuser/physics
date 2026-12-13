# Run 2417: the observer's mark, and the half day in sixty ticks

**Searched first.** QUA-096 (a mark needs a meeting; a reading is where two meet), QUA-089 (for a pair the far places
only turn; the one reading is where the two meet), P4 (counts are not below nothing and the wall only adds, said from
one side), BOT-093 (P1: the total grows in time), CRY-NEW-213 (run 2416, the universe on E12's tick, the machine runs
both ways through its meetings), CRY-1829 (a root's bits by period).

**Question.** What does an observer write to the modem? From the premises: a reading is a meeting, so to read is to
take part in a meeting, and that leaves a mark. A mark is only added (P4). The machine runs both ways (run 2416). So
the arrow of time should appear where something is read, and nowhere else.

**What was built.**
- `modem.Modem.mark(label, depth)`, `marks` (only grows), `last_mark()`. The screen labels each meeting
  ('meeting k'); a meeting at tick t belongs to the window that holds the step ending at t.
- `Observer.look` marks every meeting it reads, with its depth; it calls nothing of the modem but `read` and `mark`.
- `Universe.run(n < 0)` refuses (ValueError) to go back past the latest marked meeting and stays where it is.

**Predictions.**
1. A look that reads no meeting writes nothing; the universe runs back to its start.
2. A look that reads a meeting writes one mark; the universe runs back to the meeting and not past it.
3. The machine alone still runs back past it (the arrow is in the mark, not the machine).
4. Looking again adds nothing; a second observer adds its own mark.

**Results.** All four confirmed (tests `test_a_look_that_reads_no_meeting_writes_nothing`,
`test_a_mark_is_only_added_and_the_universe_will_not_run_back_past_it`): hydrogen looked at for a year by two
observers leaves no mark and runs back to 0; an electron and a positron that annihilate at tick 1, unread, run back
to 0; read, mark (1, meeting 0, depth 0) and the universe stops at tick 1; the world's own unstep still goes to 0.

**The half day (asked in the session: sixty ticks, and a 15).** The day (30) and the links (4) share a factor 2:
tick and link realign after lcm(30, 4) = 60 ticks, two days, half a year. Each link gets 15 ticks there, one half of
the day: links 0 and 2 the even ticks, links 1 and 3 the odd ones. A year gives each link the same half twice, not a
whole day. Hence the 15 in c_j = (f - 15 sigma (-1)^j)/2, and the hour's carriers (periods 3 and 5) add to nothing on
each link since 15 = 3 x 5. Test `test_sixty_ticks_give_each_link_one_half_of_the_day`. Nothing is missing or extra.

**Slips.** The first test read the meeting at tick 1 in the window [0, 2), not yet ticked; a meeting now belongs to
the window holding the step that ends at it ([0, 1)).

**Limits.** The mark is kept at the modem; it does not change the machine or the observer's own counts (its depth),
and the observer has no chronons of its own, so 'to read is to meet' is modelled by rule, not by the observer's
chronons meeting. Marks are per meeting and depth. A meeting read by nobody can be undone.
