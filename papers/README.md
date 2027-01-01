# The two papers and the Letter's deposited files

These are byte copies of files deposited on Zenodo, so that a clone of this repository is complete. The Zenodo records are the versions to cite:

- O. Elbracht, *The Unrestricted Tidal Sky: The Geometry of Becoming Special*, Zenodo (2026), [doi:10.5281/zenodo.24866146](https://doi.org/10.5281/zenodo.24866146).
- O. Elbracht, *Scalar-potential obstructions in Petrov type-I vacuum spacetimes*, Zenodo (2026), [doi:10.5281/zenodo.24780834](https://doi.org/10.5281/zenodo.24780834).

| File | Bytes | md5, as the Zenodo record shows it |
|---|---|---|
| [`tidal-sky/The-Unrestricted-Tidal-Sky.pdf`](tidal-sky/The-Unrestricted-Tidal-Sky.pdf) | 1087009 | `79edc3fa8f4d500398f0c89ad5a9714c` |
| [`letter/Scalar-potential-obstructions.pdf`](letter/Scalar-potential-obstructions.pdf) | 140552 | `05eebae5a03227d6d2715ed21d55f079` |
| [`letter/Supplemental-Material.pdf`](letter/Supplemental-Material.pdf) | 203431 | `c3f098b982166b73362b0a7bb49554fa` |
| [`letter/reproducibility-pack.zip`](letter/reproducibility-pack.zip) | 844090 | `e6b80c3e083791a2b73796375ba70ccf` |

[`SHA256SUMS`](SHA256SUMS) lists the sha256 of each file; from this folder, `shasum -a 256 -c SHA256SUMS` checks them.

`letter/reproducibility-pack.zip` holds the programs, the records and the Lean package of the Letter. It is kept as one unchanged file; its own README describes its contents and its limits. Its Lean package is also unpacked under [`formal/letter/`](../formal/letter/). The programs deposited with the Tidal Sky paper are unpacked under [`checks/uts-supplement/`](../checks/uts-supplement/).

## Running the deposited programs on another machine

This note is not part of the deposited material. It says the main things a reader needs and names the programs found not to run as they stand.

**Tidal Sky paper** (the 25 calculations under [`checks/uts-supplement/`](../checks/uts-supplement/)): Python 3 with SymPy. The recorded runs used Python 3.12.14 and SymPy 1.14.0 ([`records/check-runs/`](../records/check-runs/), which names no operating system). Each script overwrites its deposited output, so run it in a copy; the commands are in the section "Run the checks" of the [README](../README.md). The loop given there needs a POSIX shell.

**Letter** (inside `letter/reproducibility-pack.zip`; its README gives the commands for the witnesses, the controls and the Lean package, which also need a POSIX shell):

- Witness programs: Python 3.13 with `gmpy2`, `mpmath` and `sympy`. The records were made with Python 3.13.15, gmpy2 2.3.1, mpmath 1.3.0 and sympy 1.14.0; other versions may print some strings differently.
- Programs under `revision-checks/`: SymPy. `corollary-2/cor2_orbit.py` can repeat its Gröbner computation with Singular if given `--singular PATH`, as the recorded run did.
- Lean package: Lean 4.34.1 through `elan`, with the pinned Mathlib.
- One program does not run elsewhere as it stands: `revision-checks/branch-certificates/certs.py` has the place of its input record and of its output folder written into its lines 4 and 5 as they were on the machine that made it. Set both lines to your own paths first. Two further programs carry such a path (`witnesses/engine/ti6/ti6_common.py`, `controls/programs/ti1c_correct.py`); the archive's own runners replace it (`witnesses/tools/run_ti6_stage.py`, `controls/programs/reproduce_controls.py`), so they need no change when run as the archive's README says.
- The three Bianchi VI_h records need a text file of a book that is not shipped; the archive's README says how to supply it (`RP_STEPHANI`) and that their locator checks are otherwise reported as skipped.
- Records and build records in the archive hold absolute paths and the host name of the machine that made them (not every file holds both); the archive's README says so under "Limits", and its comparisons ignore these fields.

Where a deposited record or output names its platform, it is macOS. No run on Windows is recorded. The repository's validator, its site build and the tests named in the workflow also run on Linux there; the browser test (`tools/test_browser.py`) does not.

These files are not under the licences of this repository. They keep the terms of their Zenodo records ([LICENSES.md](../LICENSES.md)).
