# Run 2223: predictions (written before run.py)

Question (via the measurement discussion): does P3, the event of two, force a share to be the size squared,
$s(\chi)=|z_i|^2$ for $\chi=(z_1,z_2)$, i.e. the dictionary $\chi=(\sqrt\alpha e^{ia},\sqrt\omega e^{ib})$?

Set-up. A share of a line (one half of a chi, or one half of an outcome chi) is $g(|z|^2)$: phase-blind per half
(given). On one chi, normalisation is $g(x)+g(1-x)=1$. P3's event on two chi $a,b\in\mathbb C^2$:
$s=(a+b)/\sqrt2$, $d=(a-b)/\sqrt2$ ("adds, takes as much of one as of the other, done twice gives back": the
$1/\sqrt2$ is forced by $H^2=1$).

1. Outcome weights of the event: $|s|^2=\tfrac12(|a|^2+|b|^2)+\mathrm{Re}\langle a,b\rangle$,
   $|d|^2=\tfrac12(|a|^2+|b|^2)-\mathrm{Re}\langle a,b\rangle$: degree 2 in the chi; the difference of the channels is
   the conjugate cross term $2\,\mathrm{Re}\langle a,b\rangle$ (QUA-099's $\mathrm{Re}(q_a\bar q_b)$); no other degree
   appears. PREDICT: yes, exact.
2. Of the powers $\sum|z|^p$ the event keeps only $p=2$. PREDICT: yes (PREMISES.md already says so by hand).
3. On ONE chi (two lines) P3 adds nothing to $g(x)+g(1-x)=1$: the event maps the two-line simplex to itself, so
   $g(x)=x+c\,x(1-x)(1-2x)$ (degree 6 in chi) and $x+c\sin 2\pi x$ pass. PREDICT: yes; this is where Gleason's
   dimension-2 failure shows.
4. On the PAIR (P3's own setting: two chi, four lines, one shared normalisation, because the outputs $s,d$ are not
   separately normalised, $|s|^2=1+\mathrm{Re}\langle a,b\rangle$), with the same $g$ on every line ("the lines are
   treated alike") and the shares of the event's four half-outcomes adding to one: every point of the 4-simplex is an
   event output, so $\sum_{i=1}^4 g(x_i)=1$ on the whole simplex, hence $g(0)=0$ and $g(x)+g(y)=g(x+y)$ (Cauchy).
   Continuous (or polynomial, or bounded on an interval) $g$ is then $g(x)=x$. PREDICT: yes; polynomial $g$ of
   degree up to 8 has the unique solution $g=x$; the counterexamples of 3 fail on an exact state.
5. On the states the events actually reach (amplitudes in $\mathbb Z[\zeta_8,1/2]$), the Galois twist
   $g=\sigma$ ($\sqrt2\to-\sqrt2$) is additive and positive, so it passes 4 as well: the pair removes every
   non-additive $g$ but not the twist. PREDICT: the general solution there is $t\,x+(1-t)\,\sigma(x)$, $t\in[0,1]$
   (CRY-2030's family); so the dictionary does NOT leave the ledger outright: its extra content beyond CRY-2030's
   continuum premise is supplied by P3 on the pair, and what is left is the same one put-in (merge, not removal).
6. BOT-244: P3's sum and difference is a real map and keeps BOTH $\sum|q|^2$ and $\sum \mathrm{Re}(q^2)$; it does not
   decide alone. The single-wire quarter turn (adopted with the tick, 25 Nov) flips the plain square's sign and keeps
   the size; positivity (P4) and "sums to one for every chi" exclude plain squares. PREDICT: sizes squared, decided by
   the turns and P4, not by sum and difference alone.

Kinds: 1, 2, 3 computed exactly (sympy); 4 by hand (Cauchy) with an exact polynomial check; 5 computed exactly on
reached states plus by hand (Q-linear maps on $\mathbb Z[\sqrt2,1/2]$); Gleason in dimension $\ge3$ cited from memory.
