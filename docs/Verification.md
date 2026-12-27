# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Module inventory](Modules.md) · [Comparator log](verification/compare.log) ·
[Verify log](verification/verify.log) · [Axioms](verification/axioms.log) ·
[Palomar static log](verification/contract.log) ·
[Checksums](verification/SHA256SUMS)

This document records the complete Linux x86-64 verification executed directly
on this standalone repository on 2026-12-27 UTC, together with the offline
integrity checks and static contract audits. These records constitute a local
self-assessment and do not represent hosted Palomar execution or third-party
peer review.

## Dual-kernel comparison summary

[`comparator.json`](../comparator.json) names all seven comparison targets in
the `Heisenberg` namespace (`exchange_clocks`, `spontaneous_order`,
`stationary_clocks`, `winding_limit`, `bloch_law`, `two_tag_scattering`,
`dyson_stiffness`). [`Challenge.lean`](../Challenge.lean) imports only
`Mathlib`, defines the microscopic model and seven predicates independently,
and places a single `private axiom question` at the end to supply the seven
Comparator question declarations. [`Solution.lean`](../Solution.lean) never
imports `Challenge.lean`, matches the shared model definitions via
[`Dyson/Statement.lean`](../Dyson/Statement.lean), and uses only Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry` and zero `native_decide`.

On 2026-12-27 UTC (`15:45:42Z`), [`scripts/verify.sh`](../scripts/verify.sh)
validated the source tree, checked the three rational certificate files,
verified all `1,292` buildable modules across 11 disjoint waves (`21` Lake
jobs), ran [`Audit.lean`](../Audit.lean), and invoked
[`scripts/compare.sh`](../scripts/compare.sh) inside `bubblewrap` on a Linux
x86-64 host, adding `con-ron --jobs=2 --verified` only to a temporary
configuration file while keeping [`comparator.json`](../comparator.json) free
of `external_kernels`
([`verify.log`](verification/verify.log),
[`compare.log`](verification/compare.log)):

| Stage | Result | Measured duration / observation |
| --- | --- | ---: |
| Full module build (`1,292` modules, `20,835` Lake jobs) + 11-wave verification (`VERIFY_JOBS=4`) | Exit `0` (all `1,292` `.olean`s accounted for, unchanged across waves) | `59.21 s` (wave verification pass) |
| Axiom audit ([`Audit.lean`](../Audit.lean), `38` declarations) | All `38` use `[propext, Classical.choice, Quot.sound]` only | `2.09 s` |
| `con-ron --jobs=2 --verified` | `con-ron: accepted 91223 declarations (--verified)` | ~`21 s` (`7` samples, `152.22 s`–`170.25 s`) |
| Lean `4.36.0` default kernel (`leanchecker`) | `Lean default kernel accepts the solution` | ~`3 min` (`58` samples, `173.26 s`–`344.51 s`) |
| Dual-kernel Comparator total (dependency check, export, comparison, both kernels) | Exit `0` (`Your solution is okay!`) | `285.31 s` |
| End-to-end `scripts/verify.sh` pass | `PASS` (exit `0`, `Source SHA256` & `.olean` mtimes unchanged) | `346.96 s` (`347.03 s` wrapper) |

## Memory and resource measurements

[`scripts/measure.py`](../scripts/measure.py) sampled `/proc/<pid>/smaps_rollup`
every `3 s` across the command process tree on Linux (summing PSS across
descendants; [`resources.json`](verification/resources.json),
[`samples.tsv`](verification/samples.tsv)):

* **Full `verify.sh` pass (`115` samples):** peak sampled process-tree PSS
  `7,848,737 KiB` (~`7.49 GiB`, observed during `leanexport`), peak `con-ron`
  PSS `2,189,927 KiB` (~`2.09 GiB`), peak `leanchecker` PSS `1,498,863 KiB`
  (~`1.43 GiB`), `2` skipped/exited PID reads.
* **Unsampled single-process `getrusage` max RSS:**
  `3,852,544 KiB` (~`3.67 GiB`).

Because sampling occurs at `3 s` intervals and shared-page accounting depends
on the host, these numbers serve as local VM reference measurements rather than
hosted-runner guarantees.

## Verification scope and auxiliary audits (2026-12-27 UTC)

1. **Full build, wave check, certificate check, and dual-kernel acceptance (`scripts/verify.sh`).**
   After compiling all `1,292` buildable modules (`lake --no-ansi --no-cache build Challenge Solution`,
   `20,835` Lake jobs, exit `0`), `VERIFY_JOBS=4 scripts/verify.sh` verified the
   checkout and disjoint 11-wave / 21-job build plan (`1,292` modules, `0`
   unreachable), confirmed byte-for-byte agreement of `CertU.lean`, `CertV.lean`,
   and `Rows.lean` via [`scripts/moments.py --check`](../scripts/moments.py),
   confirmed all `38` declarations in [`Audit.lean`](../Audit.lean) depend solely
   on `[propext, Classical.choice, Quot.sound]`
   ([`axioms.log`](verification/axioms.log)), and passed
   [`scripts/compare.sh`](../scripts/compare.sh) under both
   `con-ron --jobs=2 --verified` (`91,223` exported declarations) and Lean
   `4.36.0`'s default kernel (`285.31 s`, exit `0`,
   [`compare.log`](verification/compare.log)) with all `1,292` `.olean`
   artifacts and `Source SHA256` unchanged throughout
   ([`verify.log`](verification/verify.log)).
2. **Static `PalomarSubmission` audit and auxiliary checks.**
   [`contract.log`](verification/contract.log) records the static validation of
   `formalization.yaml` (v0.4), `inspect_lean_sources` (`1,293` `module` files,
   max `10,000` lines), `reject_committed_build_artifacts`, `comparator.json`,
   canonical Apache-2.0 `LICENSE`, Lean `v4.36.0`, all `9` pinned manifest
   dependencies, and the `con-ron` binary SHA-256.
   [`imports.log`](verification/imports.log) confirms closure of the `809`-module
   `Dyson.Core` layer, transitive reachability (`Solution` `1,291`, `Audit`
   `1,292`), and disjointness of `Challenge.lean`.
   [`heat.log`](verification/heat.log) records an independent rational-arithmetic
   heat-kernel / Euler-transform cross-check whose intervals lie strictly inside
   Lean's certified intervals (not read by any Lean proof).

Note on build diagnostics: the Lean build emits non-fatal linter warnings
(unused variables, redundant `simp` arguments, deprecated lemma names, and one
benign namespace-ambiguity note in `Dyson/Core/Replicas/Pressure.lean`),
replayed verbatim in `compare.log`; all proof terms and kernel checks succeeded
cleanly.

## Pinned environment and fingerprints

| Item | Checked value |
| --- | --- |
| Lean toolchain | `leanprover/lean4:v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) |
| Mathlib | `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `9` pinned packages) |
| `lake-manifest.json` SHA-256 | `1048f020a53927bc945eb75934fb41767e7949942f3142626594bafdbb5bc18e` |
| Apache-2.0 [`LICENSE`](../LICENSE) SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` |
| Palomar `con-ron` (`v4.37.0-rc2`) SHA-256 | `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| `bwrap` (`0.12.0`) SHA-256 | `edbc45ca6d36a62a20856a62a2120ca62d736b00bf05327262d5c23acd18bf0a` |
| `Source SHA256` (Lean, scripts, Lake files, toolchain, comparator) | `4f8e89c6e1512de3dc9021427a0a3ea375129d06fcc02e51eb41c7ab6b92f95b` |
| Raw `lean-sha256` (`1,293` `.lean` files) | `7c2c49c2dec5af4e9abe03eaed9e02d21904d2434b93393b4947020b4c528a3f` |
| Lean source inventory | `1,293` `module` files (`117,547` physical lines); largest [`Dyson/Scattering/Rows.lean`](../Dyson/Scattering/Rows.lean) (`1,802` lines); [`Challenge.lean`](../Challenge.lean) `298` lines / `16,390` bytes |

## Reproducing the verification

Offline source, witness, and log-checksum checks (no Lean required):

```bash
PYTHONDONTWRITEBYTECODE=1 python3 scripts/check.py sources
PYTHONDONTWRITEBYTECODE=1 python3 scripts/moments.py --check
(cd docs/verification && sha256sum -c SHA256SUMS)
```

Full Linux x86-64 build, axiom audit, and dual-kernel Lake Comparator replay
(requires Lean `4.36.0`, Mathlib `v4.36.0` cache, `bubblewrap`, and Palomar's
`con-ron` binary):

```bash
export PATH="$HOME/.elan/bin:/opt/palomar/bin:$PATH"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export PYTHONHASHSEED=0
export COMPARATOR_BWRAP=/opt/palomar/bin/bwrap
export CON_RON=/opt/palomar/bin/con-ron
lake exe cache get
VERIFY_JOBS=4 scripts/verify.sh
```
