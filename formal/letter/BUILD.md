# Building and checking the package (version 0.6.2, 207 theorems)

This file belongs to the Lean 4 package for the Letter "Beyond the two invariants: the covector of a Petrov type-I vacuum" (`README.md`). Status: Released as version 0.6.2 on 2026-11-06; deposit: doi:10.5281/zenodo.24780834.

**In plain words.** Build the 37 Lean modules of the package one entry point at a time against Lean 4.34.1 and Mathlib at one pinned commit (thirteen `lake build` commands, 446 s of wall time in total once Mathlib is compiled and in place, the largest share (167 s) in `GSWeyl.LT26.All`; one command, `GSWeyl.LT27.All`, needs about 5.73 GB of memory). Then `sh check_axioms.sh` prints the axioms of all 207 theorems and checks, theorem by theorem, that every list is drawn from the three standard axioms and that no `sorry` occurs. `build.log` and `check_axioms.log` in this folder hold the output of these commands for this version, scrubbed of machine paths and time stamps.

The reliable route is the one that was measured: fetch the prebuilt Mathlib once, then build the thirteen targets one after another. Do not start with a plain `lake build` of the whole tree (see "Memory" below).

## Requirements

A Lean installation through `elan` (the `lean-toolchain` file selects Lean 4.34.1 automatically; the download of the toolchain by `elan` was not exercised in the measurements below, which used a machine where the toolchain was already installed) and, for the online route, network access.

## Route 1: online (fetch the prebuilt Mathlib, then build per target)

From this folder:

```
lake exe cache get                 # fetches the prebuilt Mathlib at the pinned commit (network)
lake build GSWeyl.LT12.All
lake build GSWeyl.LT13.All
lake build GSWeyl.LT13.AllD1M
lake build GSWeyl.LT14.All
lake build GSWeyl.LT15.All
lake build GSWeyl.LT16.All
lake build GSWeyl.LT22.All
lake build GSWeyl.LT24.Proofs
lake build GSWeyl.LT24.All
lake build GSWeyl.LT25.All
lake build GSWeyl.LT26.All
lake build GSWeyl.LT27.All
lake build GSWeyl.LT28.All
```

Run the thirteen `lake build` commands one after another, in this order; the grouping into thirteen commands exists only to keep the memory use and the running time of each command small. The thirteen targets are the entry-point files `GSWeyl/LT12/All.lean`, `GSWeyl/LT13/All.lean`, `GSWeyl/LT13/AllD1M.lean`, `GSWeyl/LT14/All.lean`, `GSWeyl/LT15/All.lean`, `GSWeyl/LT16/All.lean`, `GSWeyl/LT22/All.lean`, `GSWeyl/LT24/Proofs.lean` (built before `GSWeyl/LT24/All.lean` as a command of its own), `GSWeyl/LT24/All.lean`, `GSWeyl/LT25/All.lean`, `GSWeyl/LT26/All.lean`, `GSWeyl/LT27/All.lean` and `GSWeyl/LT28/All.lean`; the build logs of this version name every one of the 37 modules of the package as built, compiled or replayed by these thirteen commands. Building Mathlib from source instead of `lake exe cache get` also works but takes many hours.

What `lake exe cache get` does, as observed in an earlier measurement of the public route on a clone with the same `lake-manifest.json` (a timing on one network, not a promise):

- it clones 9 dependencies from GitHub (about 0.59 GB on disk);
- it downloads about 451 MB (8908 files) of prebuilt Mathlib objects from `cache.mathlib.org`;
- Lake itself makes one anonymous lookup at `reservoir.lean-lang.org` (a third host, answer 404, nothing downloaded);
- it took 135 s to 185 s on that network;
- the Mathlib revision fetched was equal to the pin in `lake-manifest.json` (`d13f23b723b8a846827a245b89c10fc7d3f11612`).

This route (`cache get`, then the thirteen commands) is documented here as the public route. The `cache get` step itself was not run for this version of the package; the thirteen build commands were run as described under "Route 2".

## Route 2: offline (compiled dependencies already on disk)

If you already have a build tree for this exact toolchain and Mathlib commit (for example the folder of another project with the same `lake-manifest.json`), no download is needed. Copy its compiled dependencies into this folder and build the same thirteen targets:

```
mkdir -p .lake
cp -R /path/to/other-project/.lake/packages .lake/packages     # on macOS/APFS add -c for a copy-on-write clone
lake build GSWeyl.LT12.All
lake build GSWeyl.LT13.All
lake build GSWeyl.LT13.AllD1M
lake build GSWeyl.LT14.All
lake build GSWeyl.LT15.All
lake build GSWeyl.LT16.All
lake build GSWeyl.LT22.All
lake build GSWeyl.LT24.Proofs
lake build GSWeyl.LT24.All
lake build GSWeyl.LT25.All
lake build GSWeyl.LT26.All
lake build GSWeyl.LT27.All
lake build GSWeyl.LT28.All
```

If Lake starts to fetch anything, stop: the dependency cache is incomplete or at another commit. The build recorded in `build.log` was done this way, in a copy of this folder; nothing was downloaded, no module outside `GSWeyl.*` was compiled, and the files of the package were unchanged by the build.

## Measured sizes and times (this version, offline build in a copy of this folder)

Lean 4.34.1, Lake 5.0.0, one machine with Mathlib already compiled. The time is the wall time of the whole `lake build` command; the peak is the sampled sum of resident memory over the process tree (one sample every 15 s; a target that finished before the first sample has no figure). The column "modules" is the number of `GSWeyl.*` modules for which the output of the command shows a Built, Compiling or Replayed line.

| target | modules | theorems printed | wall time | peak memory |
|---|---|---|---|---|
| `GSWeyl.LT12.All` | 3 | 17 | 56 s | 4.24 GB |
| `GSWeyl.LT13.All` | 3 | 16 | 23 s | 6.97 GB |
| `GSWeyl.LT13.AllD1M` | 3 | 2 | 16 s | 6.45 GB |
| `GSWeyl.LT14.All` | 3 | 14 | 21 s | 7.50 GB |
| `GSWeyl.LT15.All` | 3 | 14 | 18 s | 1.83 GB |
| `GSWeyl.LT16.All` | 3 | 22 | 27 s | 7.11 GB |
| `GSWeyl.LT22.All` | 3 | 0 (not printed by the build) | 18 s | 2.17 GB |
| `GSWeyl.LT24.Proofs` | 2 | 0 (not printed by the build) | 20 s | 6.87 GB |
| `GSWeyl.LT24.All` | 3 | 0 (not printed by the build) | 19 s | 7.41 GB |
| `GSWeyl.LT25.All` | 3 | 0 (not printed by the build) | 17 s | 2.13 GB |
| `GSWeyl.LT26.All` | 3 | 0 (not printed by the build) | 167 s | 8.40 GB |
| `GSWeyl.LT27.All` | 4 | 0 (not printed by the build) | 27 s | 5.73 GB |
| `GSWeyl.LT28.All` | 3 | 0 (not printed by the build) | 17 s | 4.75 GB |
| total | | 85 printed by the build (207 checked by `check_axioms.sh`) | 446 s | 8.40 GB (largest, `GSWeyl.LT26.All`) |

`sh check_axioms.sh` took 5 s. A memory budget of 16 GB per command was enough for every target, including `GSWeyl.LT27.All` (sampled peak 5.73 GB; declared at 40 GB in the measurement, not stopped, status 0); the 33.23 GB of version 0.5.1 was measured with an unrelated process on the build machine. The largest sampled peak of the measurement was 8.40 GB (`GSWeyl.LT26.All`).

## Memory

A plain one-shot `lake build` of the whole tree was not run for this package. For the project from which this package is built, which has the same dependencies and 37 modules (version 0.5.1 of this package had 34), a plain `lake build` reached about 60 GB of resident memory within 45 s on a 28-core machine (59.28 GB sampled sum over the process tree) and was stopped at a 20 GB limit. The cause is that Lake starts many module builds at once. Lake 5.0.0 (Lean 4.34.1) has no job-count flag: `lake build -j 4` fails with `error: unknown short option '-j'`, and `lake build --help` lists none. The memory bound therefore comes from building the thirteen targets one at a time, as above. If you need a plain `lake build`, run it only after the thirteen targets are built (it then has nothing left to compile) and give it a large memory budget.

## Expected output

- Each `lake build <target>` ends with `Build completed successfully`.
- Each of the six `All*.lean` files of `GSWeyl.LT12` to `GSWeyl.LT16` prints `#print axioms` for every theorem of its module while it is compiled: 17 lines for `GSWeyl.LT12.All`, 16 for `GSWeyl.LT13.All`, 2 for `GSWeyl.LT13.AllD1M`, 14 for `GSWeyl.LT14.All`, 14 for `GSWeyl.LT15.All`, 22 for `GSWeyl.LT16.All`, 85 in total. The `All.lean` files of the six modules added in 0.5.1 and 0.6 print no axioms when compiled; their 122 theorems are checked by `check_axioms.sh` only. These lines only appear when the file is compiled; if the modules are already built, nothing is printed (delete `.lake/build/lib/lean/GSWeyl` and the matching `.ilean`/`.olean` files to force it, or use `check_axioms.sh`).
- 376 linter warnings (distinct positions) are printed over the thirteen builds: `GSWeyl/LT13/Proofs.lean` (25), `GSWeyl/LT14/Proofs.lean` (3), `GSWeyl/LT22/Proofs.lean` (204), `GSWeyl/LT24/Compare.lean` (114), `GSWeyl/LT26/Proofs.lean` (30). They are messages of the linters (for example `unused simp argument`, `this tactic is never executed`, `tac1 <;> tac2` hints, unused section variables), not errors; no other file warns. A command that replays an already built module prints its warnings again.

## Expected axioms

Every axiom list must be a subset of `[propext, Classical.choice, Quot.sound]`. Some theorems use fewer: `[propext]` for `w11_self` and the abstract-form identities `odd_sq_abstract`, `abstract_sq`, `abstract_cor` in `GSWeyl.LT15` and for `T4_forward` in `GSWeyl.LT16`; `[propext, Quot.sound]` for the reduction identity `L2_reduction`, its pointwise form `L2_pointwise` and the Frobenius steps in `GSWeyl.LT12`, for most identities of `GSWeyl.LT15`, and for `factor_abstract`, `factor_cases` and `T4_halves` in `GSWeyl.LT16`. Over the 207 theorems, 177 use all three axioms, 25 use `[propext, Quot.sound]`, 5 use `[propext]`; for the 195 theorems of version 0.5.1 the lists are those of version 0.5.1 (compared theorem by theorem). The axiom `sorryAx` or any other name means the statement is not proved from the standard axioms.

## Run the axiom check (check_axioms)

After the thirteen builds, from this folder:

```
sh check_axioms.sh
```

It runs `lake env lean check_axioms.lean`, prints the axioms of all 207 theorems, and exits with status 0 only if exactly 207 theorems are reported, every list is within the three standard axioms, and the output mentions no `sorry` or error. The number 207 is not typed into the script by hand: it is the number of `#print axioms` lines of `check_axioms.lean`, which in turn lists the 85 theorems of the six `All*.lean` files of the first five modules in module order, followed by 122 theorems of the added modules (every declaration introduced by the keyword `theorem` in their `Proofs.lean` files and in `GSWeyl/LT24/Compare.lean`: 3, 74, 4, 24, 5 and 12 for `GSWeyl.LT22`, `GSWeyl.LT24`, `GSWeyl.LT25`, `GSWeyl.LT26`, `GSWeyl.LT27` and `GSWeyl.LT28`). Definitions and structures (`GSWeyl.LT24.toLT22`, `GSWeyl.LT26.eps4`, the structure `GSWeyl.LT28.Ren` and the definitions of `GSWeyl/LT28/Statements.lean`) and any other declaration not introduced by `theorem` are not printed. To see the raw output only: `lake env lean check_axioms.lean`.

## The logs in this folder

- `build.log` holds the output of the thirteen `lake build` commands, each under a header `== lake build <target> ==`.
- `check_axioms.log` holds the output of `sh check_axioms.sh` under the header `== sh check_axioms.sh ==`; its last line before the status lines is `OK: 207 theorems, axioms within {propext, Classical.choice, Quot.sound}, no sorry`.

In both, the machine path of the build folder is replaced by `<package folder>`, the scheduler lines and the time stamps are removed (the `START` and `END` lines keep no times), and the Lean and Lake version lines and the durations printed by Lake are kept. The line `rc_<target> 0` after each build is the exit status of that command.
