# Formal proofs

## `letter/`: the Lean 4 package of the Letter

The Letter is *Scalar-potential obstructions in Petrov type-I vacuum spacetimes* ([doi:10.5281/zenodo.24780834](https://doi.org/10.5281/zenodo.24780834)).

This folder holds the files of the folder `lean/` inside the reproducibility pack deposited with the Letter ([doi:10.5281/zenodo.24780834](https://doi.org/10.5281/zenodo.24780834)), each a byte copy. One file of the deposit is not copied: the package's packaging manifest, `PACKAGE-MANIFEST.json`, which the package's own README mentions; it is in the deposit. [`SHA256SUMS-letter`](SHA256SUMS-letter) lists the checksum of each of the 59 files here; compare them with the deposit.

- Version 0.6.2: 37 Lean modules and 207 theorems, for Lean 4.34.1 with Mathlib at one pinned commit (`letter/BUILD.md`, `letter/lean-toolchain`, `letter/lake-manifest.json`).
- What it proves and what it does not: `letter/README.md`, sections "What is proved" and "What is not proved". It machine-checks algebraic steps of the Letter's proofs. The Letter says that its principal theorem is not formalized end to end.
- Which theorem serves which statement of the Letter: `letter/DICTIONARY.md`.
- Which axioms each theorem depends on: `letter/check_axioms.log`, produced by `letter/check_axioms.sh`.
- How to build it: `letter/BUILD.md`. The build fetches a prebuilt Mathlib and is not part of this repository's automatic checks.

The comments in the Lean files refer to the working notes and scripts they were written from.

No result in this repository carries the status **formally-checked**. That status needs a decision with its evidence, as [GOVERNANCE.md](../GOVERNANCE.md) describes.
