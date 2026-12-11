import json, sys, numpy as np, race940 as rc
z = np.load("results/probe/probe_i1.npz"); spec = json.loads(str(z["spec"]))
R, L = spec["R"], spec["L"]
print(f"integ {float(z['integ_seconds']):.1f} s -> {float(z['integ_seconds'])/(R*L)*1e6:.0f} us per replica-tick; analyse {float(z['analyse_seconds']):.1f} s; drift E {float(z['drift']):.1e} |M| {float(z['norm_drift']):.1e}")
for rd in rc.READS:
    cs, no = z[f"{rd}_lagcs"], z[f"{rd}_lagno"]; c = cs.sum(0) / np.maximum(no * R, 1)
    print(rd, "P(heat)", z[f"{rd}_hmean"].mean().round(4), " c(t) at t=1,4,16,32,64:", [round(float(c[rc.LAGS.index(t)]), 4) for t in (1, 4, 16, 32, 64)])
TG = rc.TGRID; print("TGRID", TG)
def show(f, pre, N, iT, iD):
    g = f[f"{pre}_N{N}_gapsum"][iT, iD].sum(0); b = f[f"{pre}_N{N}_b2b"][iT, iD].sum(0)
    fi = f[f"{pre}_N{N}_fires"][iT, iD].sum(0); en = f[f"{pre}_N{N}_entries"][iT, iD].sum(0)
    n = f[f"{pre}_N{N}_n"][iT, iD].sum(0); st = f[f"{pre}_N{N}_starts"][iT, iD].sum(); du = f[f"{pre}_N{N}_durs"][iT, iD].sum()
    rep = f[f"{pre}_N{N}_rep"][iT, iD].sum(0); nmk = f[f"{pre}_N{N}_nmk"][iT, iD].sum(0)
    Pt, Pb = g / g.sum(), b / b.sum(); th = en / np.maximum(fi, 1); Pei = (en) / en.sum()
    w = rc.WEIGHTS[N]; ml = rc.ml_law(rc.tables(N, TG[iT])[1])
    return dict(T=TG[iT], marks=int(b.sum()), Ptrig=Pt.round(3).tolist(), Pref=Pb.round(3).tolist(), ML=ml.round(3).tolist(), PEI=Pei.round(3).tolist(),
                theta=th.round(3).tolist(), dur=round(du/st,1), repeat=round(rep.sum()/nmk.sum(),3), p_meas=(fi/n).round(5).tolist(), p_tuned=rc.tables(N, TG[iT])[1].round(5).tolist())
for rd in rc.READS:
    for iD, d in enumerate(spec["deltas"]):
        for iT in (0, 5, 10, 14):
            print(rd, "D", d, show(z, rd, 3, iT, iD))
for nm, pre in (("iid", "iidbits"), ("ideal", "ideal")):
    f = np.load(f"results/probe/probe_ctrl_{nm}.npz")
    for iT in (0, 5, 10):
        print(nm, show(f, pre, 3, iT, 0))
