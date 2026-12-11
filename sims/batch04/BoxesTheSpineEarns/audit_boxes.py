"""Enumerate all named records in registry/results/crystal.jsonl and cross-reference
with headlines, parts, named_stands.json, and records from CRY-780 onward."""

import json
import os
import sys
from collections import defaultdict

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import registry  # noqa: E402


def main():
    recs = registry.load("new")
    by_id = {r["id"]: r for r in recs}
    parts_map = registry.parts_of(recs)
    stands = registry.stands()
    hls = registry.headlines()

    # Map record id -> headline ids / keys
    rec_to_hls = defaultdict(list)
    for h in hls:
        hl_tag = f"{h['id']} ({h['key']})"
        for rid in h.get("records", []) + h.get("names", []) + h.get("putins", []):
            rec_to_hls[rid].append(hl_tag)
        for p in h.get("parts", []):
            for rid in p.get("records", []):
                rec_to_hls[rid].append(hl_tag)

    named = [r for r in recs if "name" in r]
    whole_list = []
    non_whole_list = []

    for r in named:
        rid = r["id"]
        pts = parts_map.get(rid, [])
        fl = registry.fill_level(r, pts)
        is_whole = (fl == 3)
        entry = {
            "id": rid,
            "name": r["name"],
            "rung": r.get("rung", ""),
            "status": r["status"],
            "whole_flag": bool(r.get("whole", False)),
            "fill_level": fl,
            "lean": r.get("lean", []),
            "target_lean": r.get("target_lean", []),
            "parts": [
                {
                    "id": p["id"],
                    "status": p["status"],
                    "lean": p.get("lean", []),
                    "title": p["title"],
                    "open": p.get("open", ""),
                }
                for p in pts
            ],
            "see": r.get("see", []),
            "headlines": sorted(set(rec_to_hls.get(rid, []))),
            "stand": stands.get(rid, ""),
            "title": r["title"],
            "open": r.get("open", ""),
        }
        if is_whole:
            whole_list.append(entry)
        else:
            non_whole_list.append(entry)

    # Also list records >= CRY-780 that reference any non-whole named record
    non_whole_ids = {e["id"] for e in non_whole_list}
    late_links = defaultdict(list)
    for r in recs:
        num = int(r["id"].split("-")[1])
        if num >= 780:
            refs = set(r.get("see", []))
            if r.get("part_of"):
                refs.add(r["part_of"])
            for ref in sorted(refs & non_whole_ids):
                late_links[ref].append(
                    {
                        "id": r["id"],
                        "status": r["status"],
                        "part_of": r.get("part_of"),
                        "lean": r.get("lean", []),
                        "title": r["title"],
                    }
                )

    for e in non_whole_list:
        e["late_links_780_plus"] = late_links.get(e["id"], [])

    out = {
        "total_named": len(named),
        "whole_count": len(whole_list),
        "non_whole_count": len(non_whole_list),
        "whole_ids": [{"id": e["id"], "name": e["name"], "lean": e["lean"]} for e in whole_list],
        "non_whole": non_whole_list,
    }

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "named_inventory.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2, ensure_ascii=False)

    print(f"Total named: {len(named)} | Whole (fill_level==3): {len(whole_list)} | Non-whole: {len(non_whole_list)}")
    print("\n--- WHOLE ---")
    for e in whole_list:
        print(f"  {e['id']} | {e['name']} | status={e['status']} | parts={len(e['parts'])} | lean={e['lean']}")
    print("\n--- NON-WHOLE ---")
    for e in non_whole_list:
        part_str = ", ".join(f"{p['id']}({p['status']})" for p in e["parts"])
        late_str = ", ".join(f"{x['id']}({x['status']})" for x in e["late_links_780_plus"])
        print(
            f"  {e['id']} | {e['name']} | st={e['status']} fl={e['fill_level']} | "
            f"parts=[{part_str}] | late=[{late_str}]"
        )


if __name__ == "__main__":
    main()
