"""Run 226a: turn the four MC reports into notebook tables and pre-registration verdicts."""
import json
import os

import numpy as np

RES = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results')
out = []
verdict = {}
for name in ['A-labels', 'A-drift', 'A-sink', 'A-labels-decay']:
    r = json.load(open(os.path.join(RES, f'{name}_report.json')))
    m, e, x, meta = r['mc'], r['mc_err'], r['exact'], r['meta']
    a = meta['a']
    out.append(f'\n**{name}** ({meta["steps_measured"]} measured steps, {meta["minutes"]:.1f} min, '
               f'{meta["ms_per_step_mean"]:.1f} ms/step mean, {meta["walkers_end"]} walkers at the end)\n')
    out.append(f'- M: MC {m["M"]:.4f} ± {e["M"]:.4f}, exact {x["M"]:.4f} '
               f'(pull {(m["M"] - x["M"]) / e["M"]:+.2f}); per-cell U pull rms {r["U_pull"]["rms"]:.3f} over {r["U_pull"]["n"]} cells')
    s = np.array(m['s_list']); ct = np.array(m['circ_tot']); et = np.array(e['circ_tot'])
    ck = np.array(m['circ_tick']); ek = np.array(e['circ_tick'])
    outside = s >= a + 1
    pt, pk = ct[outside] / et[outside], ck[outside] / ek[outside]
    out.append(f'- loops outside matter (s = {s[outside].min()}…{s[outside].max()}): total pulls max |{np.abs(pt).max():.2f}|, '
               f'rms {np.sqrt((pt ** 2).mean()):.2f}; tick pulls max |{np.abs(pk).max():.2f}|, rms {np.sqrt((pk ** 2).mean()):.2f}')
    ins = ~outside
    out.append('- loops through matter: ' + ', '.join(f's={q}: {c:+.2f} ± {d:.2f} (exact {xx:+.2f})'
                                                      for q, c, d, xx in zip(s[ins], ct[ins], et[ins], np.array(x['circ_tot'])[ins])))
    verdict[name] = dict(outside_ok=bool(np.abs(pt).max() < 3 and np.abs(pk).max() < 3))
    if meta['labels']:
        out.append(f'- J: MC {m["J"]:.4f} ± {e["J"]:.4f}, exact {x["J"]:.4f} (pull {(m["J"] - x["J"]) / e["J"]:+.2f})')
        jm_pull = (m['J_over_M'] - m['J_over_M_source']) / e['J_over_M']
        out.append(f'- J/M: MC fit {m["J_over_M"]:.4f} ± {e["J_over_M"]:.4f}; source Ω⟨ρ²⟩ from MC conversions {m["J_over_M_source"]:.4f} '
                   f'(pull {jm_pull:+.2f}); exact {x["J_over_M"]:.4f} / {x["J_over_M_source"]:.4f}')
        out.append(f'- per-cell W̃_φ pull rms {r["W_pull"]["rms"]:.3f} over {r["W_pull"]["n"]} cells (t₉ expectation 1.13)')
        rr = np.array(m['drag_r']); om = np.array(m['drag_omega']); eo = np.array(e['drag_omega'])
        xo = np.interp(rr, np.array(x['drag_r']), np.array(x['drag_omega']))
        sel = (rr >= a + 3) & (rr <= meta['R'] - 4)
        pulls = (om[sel] - xo[sel]) / eo[sel]
        out.append(f'- equatorial ω rings ρ = {a + 3:.0f}…{meta["R"] - 4}: MC vs exact pulls rms {np.sqrt((pulls ** 2).mean()):.2f}, '
                   f'max |{np.abs(pulls).max():.2f}|; ω(ρ=10) MC {np.interp(10, rr, om):.4e} vs exact {np.interp(10, rr, xo):.4e}')
        verdict[name].update(J_over_M_ok=bool(abs(jm_pull) < 2), W_pull_ok=bool(r['W_pull']['rms'] <= 1.2))
        if meta['gamma']:
            from scipy.optimize import curve_fit
            Wphi = om * rr / 4
            s2 = sel & (Wphi > 0)
            f = lambda q, A, l: np.log(A) + np.log1p(q / l) - q / l - 2 * np.log(q)
            try:
                (A_, l_), cov = curve_fit(f, rr[s2], np.log(Wphi[s2]), p0=[1, 4], sigma=(eo[s2] * rr[s2] / 4) / Wphi[s2])
                el = float(np.sqrt(cov[1, 1]))
            except Exception:
                l_, el = float('nan'), float('nan')
            ell0 = 1 / np.sqrt(6 * meta['gamma'])
            out.append(f'- screening length (fit to rings with W̃_φ > 0): ℓ = {l_:.2f} ± {el:.2f} vs 1/√(6γ) = {ell0:.2f} '
                       f'({100 * (l_ / ell0 - 1):+.1f} %)')
            verdict[name]['screened_ok'] = bool(abs(l_ / ell0 - 1) < 0.2)
print('\n'.join(out))
print('\nverdicts:', json.dumps(verdict))
