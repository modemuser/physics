# Run 2945: C keeps the hand, and every mass is a square

An equation chapter (test_keeps_hand), new module observer.particles.keeps_hand; two_in_one_go and mass_in_ticks take half the mirror from it.

## Searched first

The half mirror as the root of two: ONE-654 (run 2918). Two in one go: ONE-675. Between two swaps a body is light: ONE-673. The open point of ONE-680: half the mirror has no turn. No record asks whether C
keeps the hand, or what the opposite-hand count drops.

## Tested and why

The owner: "I bet C isn't built quite right ... So let's concentrate on math and fix C at the same time". The line for C is the one Koide's formula comes from.

## By hand

G the swap, G^2 = 1. C M C with C = a + b G, M = m G: m ((a^2 + b^2) G + 2 a b), values m (a + b)^2 and -m (a - b)^2. One mass for particle and antiparticle needs a b = 0.
One mirror: ((1 + k) + (1 - k))/sqrt2 = sqrt2, b = 0. Two: (1 + k)(1 + k')/2 + (1 - k)(1 - k')/2 = 1 + k k', b not nought.
A turn e on half the mirror: sqrt2 (cos e + i sin e k), b not nought. By the area rule staying has d = 0 and no turn.
The still up mode: 2 + 2T + T^2 = (1 + T)^2 + 1 becomes (1 + T)^2.

## Predicted before running

(1) All one-mirror masses unchanged: held. (2) Heaviest up quark 3.18 to 2.85: held, 2.853. (3) Every mass a square: held. (4) Top to charm gets worse, about 125: held, 125.2, and said before the build.

## Results

In the record (ONE-681).

Checks: test_keeps_hand 9 of 9, eight of them red before the module was there; of the 67 dependent modules and guards 63 pass, and the four red are those red before the run (test_config, test_numbers, test_one_text,
test_order_in_use with 166 cached functions); none names the new module. Full suite not run.

## Slips

The swap stood in C since run 2939. The count on the opposite hand hid it: a filter that drops something should have been asked what it drops.

## Limits

Only the turns that join a particle's two halves are looked at. The count on the opposite hand is still needed for what a turn leaves alone and for the neutrinos. The quarter of the heaviest up quark that would swap is left
out of C and not placed anywhere else.
