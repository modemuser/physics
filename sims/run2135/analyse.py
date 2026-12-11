"""tables for the lab notes from res_A.json, res_B.json, res_X.json, spec.json"""
import json, numpy as np
A = json.load(open('res_A.json')); B = json.load(open('res_B.json')); X = json.load(open('res_X.json'))
TS = sorted({o['T'] for o in A})
def get(eps, T, tag, L=A):
    for o in L:
        if o['eps'] == eps and o['T'] == T and o['tag'] == tag: return o
def adv(o): return o['adv'].get('adv') if o and o['adv'].get('adv') is not None else np.nan
print('## A1 perihelion: adv per orbit (20 orbits, e = 0.3, K = 64, ell = 0.02 a); smooth in units of 6piM/(a(1-e^2)); others: (adv - adv_smooth)/adv_smooth')
for eps in (0.01, 0.005):
    pred = 6 * np.pi * eps / 0.91
    print(f'\neps = {eps}')
    print('| T | smooth /6pi | levin r0=0 | levin r0=1/2 | levin rand (mean of 4 +- sd) | per-orbit sd (levin r0=0) | counted level r0=0 | XA carry r0=0 | XA carry rand | XA smooth /6pi | max|J|/v levin | a_o/a-1, e_o levin |')
    print('|---|---|---|---|---|---|---|---|---|---|---|---|')
    for T in TS:
        s = get(eps, T, 'smooth'); a_s = adv(s)
        f = lambda tag: (adv(get(eps, T, tag)) - a_s) / a_s
        rnd = [f(f'levin r0=rand s{k}') for k in (1, 2, 3, 4)]
        L0 = get(eps, T, 'levin r0=0')
        print(f"| {T:.0e} | {a_s/pred:.5f} | {f('levin r0=0'):+.2e} | {f('levin r0=1/2'):+.2e} | {np.mean(rnd):+.2e} +- {np.std(rnd):.1e} | "
              f"{L0['adv'].get('sd', np.nan)/a_s:.1e} | {f('carry r0=0'):+.2e} | {f('XA carry r0=0'):+.2e} | {f('XA carry rand s1'):+.2e} | "
              f"{adv(get(eps, T, 'XA smooth'))/pred:.5f} | {L0['diag'][0]:.2e} | {L0['adv'].get('a_o',np.nan)*eps-1:+.1e}, {L0['adv'].get('e_o',np.nan):.4f} |")
print('\n## A2 force error (carry minus smooth at the same state, / Newton), levin r0=0: rms of the W-tick window mean; and mean radial (bias)')
for eps in (0.01, 0.005):
    for T in (10000, 100000, 1000000):
        o = get(eps, T, 'levin r0=0'); w = o['win']
        print(f"eps={eps} T={T:.0e}: " + ', '.join(f"W={W}: {r:.2e}" for W, r, n in zip(w['W'], w['rms'], w['n']) if n > 3) + f"; mean radial {o['diag'][4]:+.2e}, tangential {o['diag'][5]:+.2e}")
    for T in (10000, 100000, 1000000):
        o = get(eps, T, 'carry r0=0'); w = o['win']
        print(f"   counted level eps={eps} T={T:.0e}: " + ', '.join(f"W={W}: {r:.2e}" for W, r, n in zip(w['W'], w['rms'], w['n']) if n > 3) + f"; mean radial {o['diag'][4]:+.2e}; <u g>/<u g>_s {o['diag'][11]:.3f}")
print('\n## A3 velocity error max |sum (a - a_s) dt| / v_c (levin r0=0, counted r0=0, XA) against T')
for eps in (0.01, 0.005):
    print(f'eps={eps}: ' + '; '.join(f"T={T:.0e}: {get(eps,T,'levin r0=0')['diag'][0]:.2e}, {get(eps,T,'carry r0=0')['diag'][0]:.2e}, {get(eps,T,'XA carry r0=0')['diag'][0]:.2e}" for T in TS))
print('\n## A4 K scan: (adv - adv_smooth)/adv_smooth and max|J|/v')
for eps in (0.01, 0.005):
    for K in (64, 256, 1024, 4096, 16384):
        row = []
        for T in (1000, 10000, 100000):
            s = adv(get(eps, T, 'smooth'))
            for tag in ((f'carry r0=0 K={K}', f'levin r0=0 K={K}') if K > 64 else ('carry r0=0', 'levin r0=0')):
                o = get(eps, T, tag); row.append(f"{(adv(o)-s)/s:+.1e}/{o['diag'][0]:.1e}")
        print(f'eps={eps} K={K}: [counted, levin] x T=1e3,1e4,1e5: ' + '  '.join(row))
print('\n## A5 integer checks (XA): failures', sum(o['diag'][7] for o in A if o['tag'].startswith('XA carry')), '; max chi in flight', max(o['diag'][8] for o in A if o['tag'].startswith('XA carry')))
print('\n## B: B-phi-N on eight links. adv/EIH (run2131 point-field EIH), D_P = secular change of EIH 1PN momentum per orbit / (mu v_N)')
print('| eps | q | T | smooth 8-link adv/EIH | carry counted | carry levin | (levin - smooth)/smooth | D_P smooth | D_P levin |')
print('|---|---|---|---|---|---|---|---|---|')
for eps in (0.01, 0.005):
    for q in (0.25, 1.0):
        for T in (1000, 10000, 100000, 1000000):
            g = lambda tag: next(o for o in B if o['eps'] == eps and o['q'] == q and o['T'] == T and o['tag'] == tag)
            s, c, l = g('BphiN smooth 8-link'), g('BphiN carry'), g('BphiN carry levin')
            fm = lambda o: f"{o['adv_EIH']:.5f}" if o['adv_EIH'] else 'none'
            dd = (l['adv']['adv'] - s['adv']['adv']) / s['adv']['adv'] if l['adv'].get('adv') else np.nan
            fD = lambda o: f"{o['DP']:.1e}" if o['DP'] is not None else '-'
            print(f"| {eps} | {q} | {T:.0e} | {fm(s)} | {fm(c)} | {fm(l)} | {dd:+.1e} | {fD(s)} | {fD(l)} |")
print('\n## X (XB): exchange, two bodies. delay 0 = at once, 1 = each link chi its own light time, 2 = one light time (centre to centre)')
print('| eps | q | T | rule | adv/EIH | E_N/|E0| after 1, 5, 19 orbits | D_P | int fails | max in flight | in-flight rms /(m1m2/r) | fit to need (slope, r2) | fit to P_field (slope, r2) | total drift |')
print('|---|---|---|---|---|---|---|---|---|---|---|---|---|')
for eps in (0.01, 0.005):
    for q in (0.25, 1.0):
        for T in (10000, 100000, 1000000):
            for tag in ('XB smooth delay0', 'XB carry delay0', 'XB smooth delay1', 'XB carry delay1', 'XB smooth delay2', 'XB carry delay2'):
                o = next((o for o in X if o['eps'] == eps and o['q'] == q and o['T'] == T and o['tag'] == tag), None)
                if o is None: continue
                E = o['EN_per_orbit']; fl = o['inflight']
                ae = f"{o['adv_EIH']:.4f}" if o['adv_EIH'] else 'none'
                Es = ', '.join(f'{E[k]:.4f}' for k in (1, 5, 19) if k < len(E))
                Dp = f"{o['DP']:.1e}" if o['DP'] is not None else '-'
                print(f"| {eps} | {q} | {T:.0e} | {tag[3:]} | {ae} | {Es} | {Dp} | {o['diag'][0]:.0f} | {o['diag'][1]:.0f} | {fl['rms_over_m1m2_r']:.3f} | "
                      f"{fl['fit_need']['slope']:.3f}, {fl['fit_need']['r2']:.2f} | {fl['fit_Pfield']['slope']:.3f}, {fl['fit_Pfield']['r2']:.2f} | {o['P_total_drift']:.1e} |")
