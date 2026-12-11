# Run 2215: predictions (written before any computation)

Z1 of the Born derivation (CRY-2026): "a relabelling of outcomes carries the chances with it":
$p_{(U\otimes 1)\Psi}(\pi k) = p_\Psi(k)$ when $U$ sends outcome line $k$ to line $\pi k$ (up to a phase).

Searched first (see lab_notes.md). Already on the map and reused, not redone as new: CRY-1119 (Lean: the centraliser
of the tick in W(E8) is $\langle W\rangle\times\langle -1\rangle$, order 60), CRY-1001 / CRY-1568 ($W^{15} = s_\gamma$, the
reflection in the W root), CRY-1107 (60 elements invert the tick, all involutions), CRY-1633 (charpoly
$(x-1)(x+1)\Phi_3\Phi_5$), CRY-1733 (every permutation of the five chi is one element of W(E8) fixing the gluon and W roots),
CRY-1872 (the five places the tick cycles), CRY-692 / CRY-1491 (no quaternionic or complex structure commutes with
the tick), CRY-2007 (the half turn m).

## Predictions

P1 (chronon). The turns $U\in SU(2)$ that send the split $\{z_1, z_2\}$ to itself are exactly the normaliser of the
torus, $N(T) = T\cup mT$: $U$ diagonal keeps both labels, $U$ antidiagonal swaps them; so every relabelling of two
outcomes ($S_2$) is realised, and only these turns realise one. $m$ swaps $\alpha\leftrightarrow\omega$ identically, $m^2=-1$.

P2 (m inside E8). In an even (D8) frame of E8, split as $\mathbb H\oplus\mathbb H$, left multiplication by $j$ on one half
(identity on the other) is a signed permutation with two sign changes, so it is in W(D8) and in W(E8). Of the 24
Hurwitz units acting on one half only, exactly the 8 of $Q_8$ preserve the 240 roots; 4 of them ($\pm j, \pm k$) swap
$\alpha\leftrightarrow\omega$ on that half, 4 keep it. This m does not commute with the tick and does not normalise
$\langle W\rangle$.

P3 (dyadic fine-graining). On $k$ singlets, $(m^{s}\otimes m^{s})\,S^{\otimes k} = S^{\otimes k}$ for every $s\in\{0,1\}^k$
(k = 1..4), and $m^s$ sends fine label $j$ to $\pm(j\oplus s)$: a regular, transitive $(\mathbb Z_2)^k$. It contains a
transposition of fine labels only for k = 1. With exchanges of chronons added (hyperoctahedral $B_k$): transpositions
for k = 1 (1) and k = 2 (2), none for k >= 3. Zurek's step needs only transitivity (by hand), so this is enough for
every weight P3 reaches (dyadic, CRY-2027).

P4 (the tick's own relabellings). $C(W)$ recomputed: order 60. The normaliser of $\langle W\rangle$ in W(E8): order 480
($C(W)$ times the 8 units of $\mathbb Z/30$), if every Galois twist $W\mapsto W^k$, $\gcd(k,30)=1$, is realised; I am
not sure of that (guess 60 x 8 = 480; it contains CRY-1107's 60 inverting elements, so at least 120).
On the still five it induces $S_3\times S_2$ (colour transpositions realised only together with a reflection of the
ring of five), on the turning five the Frobenius group $F_{20}$ or the dihedral $D_5$. Inside $C(W)$: $W^{15}$ swaps the
two exchanged objects (the 2-outcome swap), $W^{10}$ cycles the three, $W^6$ cycles the five; $-1$ swaps every root
with its opposite (the two members of a chi pair). Orbit sizes of $C(W)$ on the 240 roots: among 2, 4?, 6, 10, 12?,
30, 60.

P5 (which M). Count-keeping relabellings in one E8 register (elements of $N(\langle W\rangle)$) act transitively only on
sets whose size divides $|N|$; with $C(W)$ only, sizes divide 60; tick by tick, the realised transitive cyclic
groups are $\mathbb Z_2,\mathbb Z_3,\mathbb Z_5$ and products. So with several registers $M = 2^a3^b5^c$; $M = 7$ and every
prime >= 11 not realised in a count-keeping way. All of W(E8) (not count-keeping) realises $S_M$ on $M$ places for
$M\le 8$ only (no 9 roots pairwise +1; by hand from the Gram matrix $I + J$), and no transitive group of any size with
a prime factor >= 11 (orbit sizes divide $|W(E8)| = 2^{14}3^55^27$).

P6 (counting). A relabelled tape has the relabelled shares (by hand; exhaustive check). On the tick's tape
$\langle W^t a, b\rangle$: for $g\in C(W)$ the tape of $(ga, gb)$ equals that of $(a,b)$ tick by tick; for $g\in N(\langle W\rangle)$
it is the same tape read in the order $t\mapsto k't$, so the day's shares are equal; for $g$ outside the normaliser
(a mover mirror of CRY-1733, $s_1$, the m of P2) some pairs change their day's shares.

P7 (verdict). Z1 reduces to equivariance: if a turn $g$ is a symmetry of the rule (it commutes with the step, or
normalises it over a day) and keeps the reading's split as a set, then the run from $g\Psi$ is the $g$-image of the run
from $\Psi$, and a relabelled count is the same count, so Z1 follows from Z3's counting definition plus equivariance.
For P3's world (the derivation as it stands: dyadic weights) the needed turns are products of m, which commute with
P3's event (trivially: they act on another tensor factor) and keep the split: supplied. For the tower's tick, the
count-keeping relabellings are $N(\langle W\rangle)$, transitive on the orbits listed in P4, which covers M = 2, 3, 5 and
products but not M = 4 in one register, nor 7, 11, .... Predict: "Z1 supplied for what the derivation needs, by the
chronon's half turn and the tick's clocks; not supplied as a general law for every relabelling (a relabelling outside
the normaliser changes the counts)". Residue: the identification of the reading's outcome lines with a tower
object the symmetry acts on (z1|z2 versus a root and its opposite) is a reading.
