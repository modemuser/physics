"""Run 928 driver: python run928.py list | full [workers]

Writes results/jobs/<id>.npz, results/progress/<id>.json, results/live.json (dashboard), milestones.
"""
import json
import multiprocessing as mp
import os
import sys
import threading
import time

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")
JOBS = os.path.join(RES, "jobs")
PROG = os.path.join(RES, "progress")
LIVE = os.path.join(RES, "live.json")
MS = os.path.join(RES, "milestones.json")


def specs():
    import roof928
    import box928
    sp = []
    plan = {"e8": (128, 32), "so16": (128, 64), "so8": (256, 64)}   # replicas per inertia, per job
    for alg, (Rinert, Rjob) in plan.items():
        for seed in (1, 2, 3, 4):
            for j in range(Rinert // Rjob):
                sp.append(dict(kind="roof", id=f"roof_{alg}_i{seed}_j{j}", alg=alg, seed=seed,
                               rep_seed=1000 * seed + j, R=Rjob, dt=0.1, ds=0.5, T=4096.0, burn=100.0,
                               lags=roof928.LAGS_SNAP))
    for L in (128, 64, 32, 16, 8):
        W = 32 if L == 128 else 64
        for j in range(4):
            sp.append(dict(kind="box", id=f"box_L{L}_j{j}", L=L, W=W, seed=7000 + 10 * L + j, t0=0,
                           lags=box928.LAGS))
    return sp


def work(spec):
    os.nice(5)
    pp = os.path.join(PROG, spec["id"] + ".json")
    if spec["kind"] == "roof":
        import roof928
        path, secs = roof928.run_job(spec, JOBS, pp)
    else:
        import box928
        path, secs = box928.run_job(spec, JOBS, pp)
    return spec["id"], secs


def write_live(sp, milestones, phase):
    jobs = []
    for s in sp:
        p = os.path.join(PROG, s["id"] + ".json")
        st = json.load(open(p)) if os.path.exists(p) else {"status": "queued", "done": 0, "total": 1}
        jobs.append({"id": s["id"], "kind": s["kind"], **{k: st.get(k) for k in
                                                            ("status", "done", "total", "elapsed", "eta", "phase")}})
    live = {"phase": phase, "updated": time.strftime("%H:%M:%S"), "milestones": milestones, "jobs": jobs}
    sp_path = os.path.join(RES, "summary.json")
    if os.path.exists(sp_path):
        live["summary"] = json.load(open(sp_path))
    tmp = LIVE + ".tmp"
    json.dump(live, open(tmp, "w"))
    os.replace(tmp, LIVE)


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "list"
    sp = specs()
    if mode == "list":
        for s in sp:
            print(s["id"], {k: v for k, v in s.items() if k not in ("lags", "id")})
        print(len(sp), "jobs")
        return
    nw = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    for d in (JOBS, PROG):
        os.makedirs(d, exist_ok=True)
    milestones = json.load(open(MS)) if os.path.exists(MS) else []
    milestones.append({"t": time.strftime("%H:%M"), "text": f"full sweep: {len(sp)} jobs started on {nw} workers"})
    json.dump(milestones, open(MS, "w"))
    stop = threading.Event()

    def ticker():
        while not stop.is_set():
            write_live(sp, milestones, "full sweep running")
            stop.wait(3)
    th = threading.Thread(target=ticker, daemon=True)
    th.start()
    t1 = time.time()
    todo = [s for s in sp if not os.path.exists(os.path.join(JOBS, s["id"] + ".npz"))]
    with mp.get_context("spawn").Pool(nw) as pool:
        for jid, secs in pool.imap_unordered(work, todo):
            print(f"{time.strftime('%H:%M:%S')} {jid} {secs:.1f}s", flush=True)
    stop.set()
    milestones.append({"t": time.strftime("%H:%M"), "text": f"full sweep done in {time.time() - t1:.0f} s"})
    json.dump(milestones, open(MS, "w"))
    write_live(sp, milestones, "full sweep done; analysis next")


if __name__ == "__main__":
    main()
