"""Run 940 driver: python run940.py probe | list | full [workers]

Writes results/<set>/<id>.npz, results/progress/<id>.json, results/live.json (dashboard), milestones.
"""
import json
import multiprocessing as mp
import os
import sys
import threading
import time

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")
PROG = os.path.join(RES, "progress")
LIVE = os.path.join(RES, "live.json")
MS = os.path.join(RES, "milestones.json")


def full_specs():
    sp = []
    # roof: 4 inertia seeds x JOBS_PER_SEED jobs x R replicas x L ticks (fixed after the probe)
    for seed in (1, 2, 3, 4):
        for j in range(JOBS_PER_SEED):
            sp.append(dict(kind="roof", id=f"roof_i{seed}_j{j}", seed=seed, rep_seed=940_000 + 100 * seed + j,
                           R=R_JOB, L=L_TICKS, burn=100.0, save_words=(j == 0)))
    for mode in ("iidbits", "ideal"):
        for j in range(CTRL_JOBS):
            sp.append(dict(kind="control", id=f"ctrl_{mode}_j{j}", mode=mode, seed=9400 + 10 * j + (mode == "ideal"),
                           R=32, L=L_TICKS))
    return sp


JOBS_PER_SEED, R_JOB, L_TICKS, CTRL_JOBS = 6, 8, 300_000, 4


def work(spec):
    os.nice(5)
    import race940
    out = os.path.join(RES, spec.get("set", "jobs"))
    pp = os.path.join(PROG, spec["id"] + ".json")
    if spec["kind"] == "roof":
        path, secs = race940.run_roof(spec, out, pp)
    else:
        path, secs = race940.run_control(spec, out, pp)
    return spec["id"], secs


def write_live(sp, milestones, phase):
    jobs = []
    for s in sp:
        p = os.path.join(PROG, s["id"] + ".json")
        try:
            st = json.load(open(p)) if os.path.exists(p) else {"status": "queued", "done": 0, "total": 1}
        except json.JSONDecodeError:
            st = {"status": "running", "done": 0, "total": 1}
        jobs.append({"id": s["id"], "kind": s["kind"], **{k: st.get(k) for k in
                                                            ("status", "done", "total", "elapsed", "eta", "phase")}})
    live = {"phase": phase, "updated": time.strftime("%H:%M:%S"), "milestones": milestones, "jobs": jobs}
    sp_path = os.path.join(RES, "summary.json")
    if os.path.exists(sp_path):
        live["summary"] = json.load(open(sp_path))
    tmp = LIVE + ".tmp"
    json.dump(live, open(tmp, "w"))
    os.replace(tmp, LIVE)


def milestone(milestones, text):
    milestones.append({"t": time.strftime("%H:%M"), "text": text})
    json.dump(milestones, open(MS, "w"))


def run_pool(sp, nw, milestones, phase):
    os.makedirs(PROG, exist_ok=True)
    for s in sp:
        os.makedirs(os.path.join(RES, s.get("set", "jobs")), exist_ok=True)
    stop = threading.Event()

    def ticker():
        while not stop.is_set():
            write_live(sp, milestones, phase)
            stop.wait(3)
    th = threading.Thread(target=ticker, daemon=True)
    th.start()
    todo = [s for s in sp if not os.path.exists(os.path.join(RES, s.get("set", "jobs"), s["id"] + ".npz"))]
    with mp.get_context("spawn").Pool(nw) as pool:
        for jid, secs in pool.imap_unordered(work, todo):
            print(f"{time.strftime('%H:%M:%S')} {jid} {secs:.1f}s", flush=True)
    stop.set()


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "list"
    nw = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    milestones = json.load(open(MS)) if os.path.exists(MS) else []
    if mode == "probe":
        sp = [dict(kind="roof", set="probe", id="probe_i1", seed=1, rep_seed=940_001, R=8, L=4000, burn=100.0,
                   deltas=[1, 4, 16], save_words=True),
              dict(kind="control", set="probe", id="probe_ctrl_iid", mode="iidbits", seed=1, R=8, L=40_000),
              dict(kind="control", set="probe", id="probe_ctrl_ideal", mode="ideal", seed=2, R=8, L=40_000)]
        milestone(milestones, "probe started (1 E8 job, 8 replicas x 4000 ticks; 2 control jobs)")
        t1 = time.time()
        run_pool(sp, 3, milestones, "probe running")
        milestone(milestones, f"probe done in {time.time() - t1:.0f} s")
        write_live(sp, milestones, "probe done")
        return
    sp = full_specs()
    if mode == "list":
        for s in sp:
            print(s)
        print(len(sp), "jobs")
        return
    milestone(milestones, f"full sweep: {len(sp)} jobs started on {nw} workers")
    t1 = time.time()
    run_pool(sp, nw, milestones, "full sweep running")
    milestone(milestones, f"full sweep done in {time.time() - t1:.0f} s")
    write_live(sp, milestones, "full sweep done; analysis next")


if __name__ == "__main__":
    main()
