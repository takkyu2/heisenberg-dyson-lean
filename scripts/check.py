#!/usr/bin/env python3
"""Project checks. Use scripts/verify.sh for the full run, or 'check.py sources'."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
BUILD = Path(".lake/build/lib/lean")
OUT = Path(os.getenv("DYSON_LOG", ".lake/audit"))
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
NAMES = [
    "Heisenberg.exchange_clocks",
    "Heisenberg.spontaneous_order",
    "Heisenberg.stationary_clocks",
    "Heisenberg.winding_limit",
    "Heisenberg.bloch_law",
    "Heisenberg.two_tag_scattering",
    "Heisenberg.dyson_stiffness"
]
CONFIG = dict(challenge_module="Challenge", solution_module="Solution",
              theorem_names=NAMES, permitted_axioms=AXIOMS)
QUESTION = "private axiom question : Exchange ∧ Order ∧ Clocks ∧ Winding ∧ Bloch ∧ TwoTags ∧ DysonSeries"
PINNED = {
    "LICENSE": "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30",
    "lake-manifest.json": "1048f020a53927bc945eb75934fb41767e7949942f3142626594bafdbb5bc18e",
}
KERNEL = "ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de"

# Each line is a wave. Commas mean multiple tips in the same Lake process.
# Check the transitive input sets *before* running any of the jobs.
PLAN = """
Core.Poisson
Thermal.Walk Core.Stable.SoftReturn Challenge Statement
Core.Geometry.TorusBounds Core.Stable.Torus
Core.Angular,Core.Projector,Core.Dilute.Positive
Core.Symmetric.Invariant Bloch.Field
Core.Revelation.Ratio Core.Mass.Tail
Core.Ergodic.Limit Core.Shelter.Grid
Core.Pointed.Average
Reservoir.Credit Core.Dyadic.Moment
Core.Limit.Physical Stride.Close Speed.Expense
Solution
"""


def require(ok, error):
    if not ok:
        raise SystemExit(error)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def inputs():
    for directory, folders, files in os.walk("."):
        folders[:] = sorted(set(folders) - {".git", ".lake"})
        for f in sorted(folders + files):
            p = Path(directory, f)
            require(not p.is_symlink(), f"symlink in checkout: {p}")
            if p.is_file():
                yield p


def source_hash(files):
    h = sha256()
    for p in sorted(files):
        if p.suffix == ".lean" or p.parts[0] == "scripts" or p.name in (
                "lean-toolchain", "lakefile.toml", "lake-manifest.json", "comparator.json"):
            h.update(f"{digest(p)}  {p.as_posix()}\n".encode("utf-8"))
    return h.hexdigest()


def modules(files):
    imports = {}
    lines = 0
    largest = (0, "")
    text = lambda p: Path(p).read_text(encoding="utf-8")
    # The question is the *only* placeholder, after all shared definitions.
    definitions = text("Dyson/Statement.lean").removesuffix("end Heisenberg\n")
    challenge = text("Challenge.lean")
    require(challenge.startswith(definitions) and challenge.count(QUESTION) == 1,
            "the independent statements differ")
    banned = re.compile(r"(?<![\w.])(?:sorry|sorryAx|native_decide|admit|axiom|unsafe|extern|"
                        r"opaque|partial|implemented_by|elab|macro|initialize|run_tac|run_cmd)\b"
                        r"|debug\.skipKernelTC")
    for p in files:
        if p.suffix != ".lean":
            continue
        name = ".".join(p.with_suffix("").parts)
        source = text(p)
        count = len(source.splitlines())
        lines += count
        largest = max(largest, (count, str(p)))
        require(count <= 10000 and source.startswith("module\n"), f"module/length: {p}")
        if name == "Challenge":
            require(count <= 300 and p.stat().st_size <= 32768, "challenge too large")
            source = source.replace(QUESTION, "")
        problem = banned.search(source)
        require(not problem, f"forbidden proof construct in {p}: {problem}")
        imports[name] = re.findall(r"^(?:public )?import ([\w.]+)$", source, re.M)
        require(imports[name], f"missing imports in {p}")
        if name == "Dyson.Core" or name.startswith("Dyson.Core."):
            require(all(k == "Mathlib" or k.startswith("Dyson.Core.") for k in imports[name]),
                    f"back edge into application from {p}")
    require(imports["Challenge"] == imports["Dyson.Statement"] == ["Mathlib"],
            "additional statement imports")
    require(imports.pop("Audit") == ["Solution"], "audit must use only the solution")
    require(all("Challenge" not in v for v in imports.values()), "Challenge is not a dependency")
    print(f"Lean sources {len(imports)+1} / {lines} lines / largest {largest}")
    print(f"Challenge {len(challenge.splitlines())} lines / {len(challenge.encode())} bytes")
    print("Question placeholder in Challenge only. Proof graph has none.")
    return imports


def plan(imports):
    def group(word):
        return [k if k in imports else "Dyson." + k for k in word.split(",")]

    def closure(roots):
        new = set()
        pending = list(roots)
        while pending:
            k = pending.pop()
            if k == "Mathlib" or k in new:
                continue
            new.add(k)
            pending.extend(imports[k])
        return new

    require(closure(["Solution"]) == imports.keys() - {"Challenge"}, "unreachable modules")
    done = set()
    waves = []
    for line in PLAN.strip().splitlines():
        wave, batch = [], set()
        for word in line.split():
            tips = group(word)
            own = closure(tips) - done
            require(own and not own & batch, f"overlapping build closures at {tips}")
            batch.update(own)
            wave.append((tips, own))
        done.update(batch)
        waves.append(wave)
    require(done == imports.keys(), "incomplete build plan")
    print(f"Disjoint build plan: {len(done)} modules, {len(waves)} waves, "
          f"{sum(map(len, waves))} Lake jobs")
    return waves


def sources():
    files = list(inputs())
    size = sum(p.stat().st_size for p in files)
    require(size <= 500 * 1024**2, "standalone checkout too large")
    print(f"Standalone source tree: {len(files)} files / {size} bytes (excludes .lake and .git)")
    for p, expected in PINNED.items():
        require(digest(Path(p)) == expected, f"unexpected {p}")
        print(p, expected)
    require(Path("lean-toolchain").read_text().strip() == "leanprover/lean4:v4.36.0",
            "toolchain mismatch")
    require(json.loads(Path("comparator.json").read_text()) == CONFIG, "unexpected comparator config")
    meta = json.loads(Path("formalization.yaml").read_text())
    require([row["declaration"] for row in meta["status"]["main_results"]] == NAMES
            and meta["alignment"]["targets"] == NAMES, "metadata target mismatch")
    fingerprint = source_hash(files)
    print("Source SHA256 (Lean, scripts, Lake files, toolchain, comparator)", fingerprint)
    return plan(modules(files)), fingerprint


def config(filename, binary):
    require(json.loads(Path("comparator.json").read_text()) == CONFIG, "unexpected comparator config")
    checker = Path(binary).resolve(strict=True)
    require(digest(checker) == KERNEL, "unexpected con-ron binary for Lean v4.36.0")
    argv = [str(checker), "--jobs=2", "--verified"]
    print("con-ron", KERNEL, flush=True)
    print(" ".join(argv), flush=True)
    Path(filename).write_text(json.dumps(dict(CONFIG, external_kernels={"con-ron": argv})) + "\n")


def run_logged(label, cmd):
    start = time.monotonic()
    print(f"{label}: {' '.join(cmd)}", flush=True)
    log = OUT / (label + ".log")
    with log.open("w") as stream:
        result = subprocess.run(cmd, stdout=stream, stderr=subprocess.STDOUT)
    content = log.read_text()
    if result.returncode:
        print(content[-6000:], file=sys.stderr)
        raise SystemExit(f"{label}: exit {result.returncode}, see {log}")
    elapsed = time.monotonic() - start
    return elapsed, content


def artifact(name):
    file = BUILD.joinpath(*name.split(".")).with_suffix(".olean")
    st = file.stat()
    return st.st_mtime_ns, st.st_size


def audit():
    time_used, content = run_logged(
        "axioms", ["lake", "env", "lean", "-j1", "-DautoImplicit=false", "Audit.lean"])
    wanted = re.findall(r"^#print axioms (\S+)$", Path("Audit.lean").read_text(), re.M)
    rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", content)
    require(set(NAMES) <= set(wanted), "incomplete root audit")
    require(sorted(k for k, _ in rows) == sorted(wanted), f"unexpected audit output\n{content}")
    for key, deps in rows:
        require(set(re.split(r",\s*", deps)) <= set(AXIOMS), f"{key}: forbidden axiom {deps}")
    print(f"Audit OK: {len(rows)} declarations, {time_used:.2f} s", flush=True)


def build(waves, jobs):
    seen = {}
    start = time.monotonic()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for i, wave in enumerate(waves, 1):
            work = []
            for j, (tips, own) in enumerate(wave, 1):
                cmd = ["lake", "build"] + [
                    x if x in ("Solution", "Challenge") else "+" + x for x in tips]
                label = f"build-{i:02d}-{j}"
                work.append((label, own, pool.submit(run_logged, label, cmd)))
            for label, own, result in work:
                elapsed, log = result.result()
                seen.update({x: artifact(x) for x in own})
                print(f"{label}: {len(own)} modules in {elapsed:.2f} s, "
                      f"warnings {log.count('warning:')}", flush=True)
            require(all(v == artifact(k) for k, v in seen.items()), f"recompiled module in wave {i}")
            print(f"wave {i} done, {len(seen)} modules accounted for", flush=True)
    print(f"Build OK: {time.monotonic()-start:.2f} s", flush=True)
    return seen


def verify(jobs):
    start = time.monotonic()
    require(1 <= jobs <= 4, "VERIFY_JOBS must be between 1 and 4")
    OUT.mkdir(parents=True, exist_ok=True)
    print("UTC", time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), flush=True)
    print("jobs", jobs, *(f"{k}={os.environ[k]}" for k in (
        "LEAN_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
        "PYTHONHASHSEED")), flush=True)
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    require("611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version, "unexpected Lean revision")
    subprocess.run(["lake", "--version"], check=True)
    waves, fingerprint = sources()
    subprocess.run([sys.executable, "scripts/moments.py", "--check"], check=True)
    print("Local pre-existing .olean files:", sum(1 for _ in BUILD.rglob("*.olean")))
    artifacts = build(waves, jobs)
    audit()
    dt, log = run_logged("compare", ["scripts/compare.sh"])
    for phrase in ("con-ron kernel accepts the solution", "Lean default kernel accepts the solution",
                   "Your solution is okay!"):
        require(log.count(phrase) == 1, f"missing or duplicate verdict: {phrase}")
        print(phrase)
    print(f"Comparator OK: {dt:.2f} s")
    require(all(v == artifact(k) for k, v in artifacts.items()), "module rebuilt during comparison")
    require(source_hash(inputs()) == fingerprint, "source inputs changed during verification")
    print("All project .olean sizes and mtimes unchanged since their wave. Source SHA256 unchanged.")
    print(f"PASS in {time.monotonic()-start:.2f} s", flush=True)


if __name__ == "__main__":
    os.chdir(ROOT)
    if sys.argv[1:] == ["sources"]:
        sources()
    elif len(sys.argv) == 4 and sys.argv[1] == "config":
        config(sys.argv[2], sys.argv[3])
    elif len(sys.argv) == 3 and sys.argv[1] == "run":
        verify(int(sys.argv[2]))
    else:
        raise SystemExit("Use scripts/verify.sh or python3 scripts/check.py sources")
