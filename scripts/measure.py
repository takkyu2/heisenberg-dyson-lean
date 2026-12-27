#!/usr/bin/env python3
"""Run one command, sampling only its descendant tree on Linux.

PSS accounts proportionally for shared Mathlib pages. Both peaks and
phase spans below are sampled. RUSAGE_CHILDREN gives the unsampled
largest individual RSS, including short-lived children.
"""
from collections import defaultdict
from pathlib import Path
import json
import os
import resource
import subprocess
import sys
import time


def sample(pid):
    pending, seen, names = [pid], set(), defaultdict(int)
    total, missed = 0, 0
    while pending:
        p = pending.pop()
        if p in seen:
            continue
        seen.add(p)
        base = Path("/proc", str(p))
        try:
            for children in base.glob("task/*/children"):
                try:
                    pending.extend(map(int, children.read_text().split()))
                except ProcessLookupError:
                    pass
                except FileNotFoundError:
                    pass
            name = (base / "comm").read_text().strip()
            names[name] += 1
            for line in (base / "smaps_rollup").read_text().splitlines():
                if line.startswith("Pss:"):
                    total += int(line.split()[1])
                    break
        except OSError:
            missed += 1
    if "con-ron" in names:
        phase = "con-ron"
    elif "leanchecker" in names:
        phase = "leanchecker"
    elif "leanexport" in names:
        phase = "leanexport"
    elif "bwrap" in names:
        phase = "sandbox"
    elif "lean" in names:
        phase = "build"
    elif "lake" in names and (names["lake"] == 1 and names["python3"] > 1):
        phase = "comparator"
    else:
        phase = "driver"
    return phase, total, missed, names["lean"]


def main():
    logdir = Path(os.environ["DYSON_LOG"])
    begin = time.monotonic()
    child = subprocess.Popen(sys.argv[1:])
    peaks, ticks = defaultdict(int), defaultdict(int)
    lost = count = compilers = 0
    with (logdir / "samples.tsv").open("w", buffering=1) as out:
        print("seconds\tphase\tpss_kib\tlost_pids\tcompilers", file=out)
        while child.poll() is None:
            phase, total, missed, active = sample(child.pid)
            print(f"{time.monotonic()-begin:.2f}\t{phase}\t{total}\t{missed}\t{active}", file=out)
            peaks[phase] = max(peaks[phase], total)
            ticks[phase] += 1
            lost += missed
            count += 1
            compilers = max(compilers, active)
            try:
                child.wait(timeout=3)
            except subprocess.TimeoutExpired:
                pass
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    data = dict(returncode=child.returncode, elapsed_s=round(time.monotonic()-begin, 2),
                user_s=round(usage.ru_utime, 2), sys_s=round(usage.ru_stime, 2),
                max_single_rss_kib=usage.ru_maxrss, sampled_peak_tree_pss_kib=dict(peaks),
                sampled_max_compilers=compilers, samples=count, samples_by_phase=dict(ticks),
                skipped_or_exited_pids=lost)
    report = json.dumps(data, indent=2, sort_keys=True) + "\n"
    (logdir / "resources.json").write_text(report)
    print(report, end="")
    return child.returncode


if __name__ == "__main__":
    raise SystemExit(main())
