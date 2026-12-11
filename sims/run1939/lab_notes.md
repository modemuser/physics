# Run 1939: own time (alpha) against the clock (alpha/omega)

new: the exact relation alpha = N*omega (own time per tick = own time per event x events per tick), so 2 alpha = N psi; which candidate rate is the chapter's clock; what a radar exchange does and does not count.
reproduced: N = alpha/omega, psi = 2 omega, N psi^2 = 1 - u^2, u = omega - alpha, null components 2 alpha, 2 omega (CRY-1510); own time of the rest/move zigzag = E (CRY-1557); gamma/beta table of the candidate clocks (CRY-660: tick arrival per arrival 1 - u gives beta 1/2, gamma 2); light time per link 4 omega^3/alpha (CRY-188, CRY-662).

## Searched first
`registry.py find clock alpha over omega event` (232 records >= half the words): on file CRY-188 (Lean: given the two rules, Schwarzschild), CRY-640 (the rules put in), CRY-649 (clock on the hop NOT derived), CRY-660 (clock follows with one assumption; 36 pairs, 3 give alpha/omega; 'tick arrival per arrival' 1-u gives beta 1/2, gamma 2), CRY-662 (one event of two per link dealt to ONE place: per-place rate (TB)/(BB) = alpha/omega), CRY-1510, CRY-1557, CRY-1383. Audit notes/core/CHAIN-TO-SCHWARZSCHILD.md: the reading of shares as clock and ruler is a put-in (CRY-640) with computed support.

## Tested
1 sympy: candidate rates (a)-(e) as functions of u, series, and the PPN reading: clock coefficient c (N ~ 1 - c u), ruler coefficient 2, gamma = 2/c.
2 dictionary in alpha, omega.
3 exact models (Fractions): (S) static places, a place emits dots on bit ticks / rest ticks, a far place with equal shares; (D) drifting reading (rest/step left-right, null components 2 alpha, 2 omega) with radar echo rate at a far rest place.
4 table per class of counts; light time per link from the two pictures.

## Predicted (before running)
- alpha = N omega exactly; 2 alpha = N psi; (a),(c) first-order half of the redshift of (b),(d); sqrt(N) agrees with 2 alpha at first order, not second.
- gamma = 2/c: only c = 2 (N = alpha/omega) gives gamma 1; 2 alpha gives gamma 2.
- (S): between static places, ratio of received dot rates = omega_A/omega_F = psi (bit dots), 2 alpha (rest dots); alpha/omega is NOT a ratio of dot rates between two places but the ratio of rest-dot rate to bit-dot rate received from one place (it needs the two kinds of dot).
- (D): echo rate at F = N exactly (k^2) up to 1/T, only because the place drifts with velocity u relative to F.
- light time per link 4 omega^3/alpha needs L = 4 omega^2 places a link and per-place time omega/alpha; a chi moving itself on its bit ticks gives 1/psi, first-order coefficient 1, not 4.

## Results (run.py, results.txt; sympy exact, Fractions, no randomness)
1 Identities exact: alpha = N omega; 2 alpha = N psi; N psi^2 = 4 alpha omega = 1 - u^2; N/psi^2 = alpha/(4 omega^3). Series: N = (d) = 1 - 2u + 2u^2; 2 alpha = 1 - u; sqrt N = 1 - u + u^2/2; cos theta = 1 - u^2/2.
2 gamma = 2/c: N gives c=2, gamma=1, C ~ 1 - 4u; 2 alpha and sqrt N give c=1, gamma=2, C ~ 1 - 3u; bit rate psi gives C ~ 1 - u. Light time per link 4 omega^3/alpha = L (=psi^2 places) x omega/alpha per place; a chi moving itself on bit ticks gives L/psi = psi.
3S Static places: bit-dot rate relative to far = 2 omega = psi, rest-dot rate = 2 alpha, exact. alpha/omega = rest-dot rate over bit-dot rate at ONE place (= mean rest run between bit dots), exact. Not a ratio of rates between two places.
3D Drift reading (+1 on omega, -1 on alpha), far rest F, echo rate at F = N: 0.4997, 0.6662, 0.2500 against 0.5, 0.6667, 0.25 (u > 0, A recedes).
4 Table printed in results.txt.

## Slips
- 3D at omega = 1/3 (u < 0): A walks back through F, the echo count is invalid (1.0 against 2); only receding cases are valid. Not rerun with F displaced.
- My first form of the 'static radar' guess (a Doppler ratio between static places) was wrong: static places give no Doppler; k^2 = 1/N needs relative drift u.

## Limits
Drift reading uses rest/step as left/right null steps (CRY-1510), not CRY-1557's rest/move; in the latter vacuum (omega 1/2) already drifts at 1/2. Whether a static place's shares are a drift is a reading. Nothing proven in Lean; nothing here derives CRY-640's clock.
