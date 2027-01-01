# The Unrestricted Tidal Sky

**A framework for vacuum general relativity that starts from the tidal response of light in every direction, and asks what the classical simplifications of special gravitational fields retain, conceal or constrain.**

[Website](https://relativityatlas.org) · [Paper](https://doi.org/10.5281/zenodo.24866146) · [Letter](https://doi.org/10.5281/zenodo.24780834) · [Results](https://relativityatlas.org/results/) · [Index of results](RESULTS.md) · [Open questions](https://relativityatlas.org/open/) · [Contribute](CONTRIBUTING.md)

## What this is

Much of the classical theory of special gravitational fields is built, in the Newman–Penrose formalism, in frames adapted to the curvature: frames whose two null legs lie along principal null directions, and transverse frames. The first kind sets the Weyl scalars Ψ₀ and Ψ₄ to zero; a transverse frame is one in which Ψ₁ and Ψ₃ vanish. Kinnersley's frame for Kerr is both at once. Teukolsky's equation, much of black-hole perturbation theory and gravitational-wave extraction in this formalism are built in them.

This work changes one thing: it makes neither choice at the start. It begins with what a narrow beam of light records of the vacuum curvature in every direction at one event, the *unrestricted tidal sky*, and recovers the principal directions and the adapted frames from it. Each classical simplification can then be asked what it keeps, what it hides and what it forces.

## What comes back, and what is new on the way

- **Petrov type** is read at one event: the principal directions are where the tide across the beam vanishes, and their coincidences give the type (Petrov; Penrose; on the observer's sky: Penrose and Rindler, Chrobok and Perlick, Perjés and Vasúth).
- **Fields of general type.** The two scalar invariants and their gradients leave four complex numbers free: the bending and shear of the axes the curvature selects (Bonanos; Edgar; Nerozzi). Bonanos noted that one half of their curl is left unspecified. New: with everything of lower order and both scalar Hessians fixed, exactly that half stays free, and local analytic vacuum fields realize every value of it.
- **Goldberg–Sachs** is an equivalence on a vacuum region. New: a rate. On a controlled ball, bending and shear of at most ε along a followed principal direction bound the curvature component Ψ₁ at the centre by a constant times the cube root of ε.
- **Hidden symmetry.** Vacuum type D has a conserved quantity along light rays (Walker and Penrose; Carter). New: away from type D, for a curvature-built candidate for the underlying Killing spinor, in the line of Bäckdahl and Valiente Kroon, the four numbers of bending and shear are the full obstruction (its outer components were given by Bäckdahl).
- **Waves.** The decoupling of the linear wave equations is read as protection by a double zero of the sky that persists: one repeated direction protects one equation (Stewart and Walker), two protect both (Teukolsky). In a transverse frame, the extra term in the exact equations of Stewart and Walker, in the operator form of Bini, Cherubini, Jantzen and Ruffini, is three times the determinant of the bending and shear.
- **Kerr.** The real part of the invariant of Aksteiner and Bäckdahl, which is constant on Kerr, is identified as a mass reading on the sky. New: within the normal forms of vacuum type D (Debever, Kamran and McLenaghan), a positive constant reading and one sign test select local Kerr.
- **The passage matters.** Two vacuum families have the same curvature at an event and the same Schwarzschild endpoint, and their bending and shear fade at different rates. The endpoint does not fix how the optics recover.

Each line above holds under the conditions of the result it summarizes; the result pages state them in full.

The paper orders these questions in one grid: is a property decided at an event, on a region, or along a transition; what determines it, which changes a reading can see, and how stably it can be recovered.

Read from this starting point, results found separately, on Petrov type, Goldberg–Sachs, hidden symmetry, Teukolsky's decoupling and Kerr, acquire a common differential reading. To our knowledge, the two frame choices have not been postponed this systematically before. The connections listed here are the ones we found; the literature is wide, and we expect many more established results to read the same way. That is why the work is published as an open workbench: take an established equation, apply the same steps, and add what you find.

> Leave no spin coefficient behind.

## The repository at a glance

This repository is the public workbench of a research method in general relativity: records of the results of two papers, the scripts deposited with *The Unrestricted Tidal Sky*, a rule for outside contributions, and the sources of the website relativityatlas.org (the Relativity Atlas).

- **What is claimed:** the 36 numbered results of the two papers: theorems, propositions, corollaries, lemmas and one classification. Two examples: a bound on one curvature component from small bending and shear along a principal direction ([Theorem 5](https://relativityatlas.org/results/uts-theorem-5/)), and two readings that select local Kerr among known type-D vacuum fields ([Theorem 20](https://relativityatlas.org/results/uts-theorem-20/)). Five are stated [below](#five-of-the-results).
- **How it was made:** with AI research agents directed by the author, Oliver Elbracht, as both papers disclose.
- **What was checked:** both papers say that their results were checked by "independently instructed derivations" and by exact computation. The project itself, not an outside party, re-ran all 25 deposited scripts on 2026-12-30; they reproduced their deposited outputs, apart from version and run-time fields. It ran the eight must-fail controls shipped with them on 2026-12-31; they failed as meant ([run record](records/check-runs/README.txt)). The scripts check computed values, not whole proofs. Every result carries the statuses *stated* and *checked-as-disclosed* and no other ([what they mean](#status-of-the-records)).
- **Licences:** code under MIT; records, text and figures under Creative Commons Attribution 4.0; the papers keep the terms of their Zenodo records ([details](LICENSES.md)). GitHub's licence box shows MIT only.
- **Where to go next:** in plain words, the [guide](https://relativityatlas.org/guide/); exact statements, the [results](https://relativityatlas.org/results/); code, [Run the checks](#run-the-checks); language models, [llms.txt](https://relativityatlas.org/llms.txt) and [atlas.json](https://relativityatlas.org/atlas.json).

## Five of the results

Each holds under the conditions printed in its statement, which the link shows in full.

- [Theorem 2](https://relativityatlas.org/results/uts-theorem-2/): at a vacuum event of general type, fixing the metric, the frame, the two scalar invariants with their first two derivatives, and the bending and shear of the frame's axes still leaves exactly three complex components of a half-curl free.
- [Theorem 5](https://relativityatlas.org/results/uts-theorem-5/): on a controlled ball in vacuum, if the bending and shear along a followed principal direction are at most ε, the size of the curvature component Ψ₁ at the centre is at most a constant times the cube root of ε.
- [Proposition 22](https://relativityatlas.org/results/uts-proposition-22/): two families of vacuum fields have the same Weyl tensor at a marked event and the same Schwarzschild endpoint, and the bending and shear there of the curves along their principal directions fade at different rates.
- [Theorem 20](https://relativityatlas.org/results/uts-theorem-20/): within one regular chart of the known normal forms of vacuum type-D fields, a mass reading that is a positive constant, together with one sign test along a repeated ray, implies that the metric is locally Kerr.
- [Letter, Corollary 1](https://relativityatlas.org/results/letter-corollary-1/): for a generic analytic vacuum field near a point, in the normalization in which the question was posed, the covector left open by the two scalar invariants is not a gradient.

The work stands on earlier results of others. Known before it were: that in a vacuum field of general type the two scalar invariants and their changes leave open how the curvature-selected axes bend and shear (Edgar, Nerozzi and Bonanos); that one half of the curl of a closely related covector is left unspecified (Bonanos); the question whether the covector left open is the gradient of a third scalar (Nerozzi); that on a regular nonflat vacuum region a repeated principal direction is equivalent to a geodesic, shear-free null congruence (Goldberg and Sachs); the conserved quantity along light rays on vacuum type D (Walker and Penrose); the null datum on a light cone, which the paper adopts as its starting point (Penrose); the outer part of the hidden-symmetry equation, for a candidate built from the curvature in this form, given through the four numbers of bending and shear of the axes (Bäckdahl); the exact equations for the extreme curvature components (Stewart and Walker); the decoupled linear wave equations on vacuum type D (Teukolsky); the normal forms of vacuum type-D fields (Debever, Kamran and McLenaghan); and the curvature invariant behind the mass reading, with its constant value on Kerr (Aksteiner and Bäckdahl).

The guide's page on [earlier results](https://relativityatlas.org/guide/connections/) names more sources and says what the paper adds to each.

## Status of the records

A status says what was done to a record. None means "true". The statuses of the results are in [`records/status.json`](records/status.json), their definitions in [`schema/status.json`](schema/status.json).

| Status | Meaning | Results that carry it |
|---|---|---|
| stated | The record is well-formed; nothing more is claimed. | 36 |
| checked-as-disclosed | Checked by the methods that the paper's own disclosure describes, and no more than that. | 36 |
| replayed | The maintainer ran the check and its controls in isolation at a named commit; the check reproduced its record and every control failed in the way its card says. | 0 |
| formally-checked | A named statement is machine-proved; the premises not formalized are listed. | 0 |
| second-engine | An independently written check reproduced the result of the check. | 0 |
| read-by-human | A named reader read the record, with a date and a scope. | 0 |
| disputed | An objection is open under a named issue. | 0 |
| withdrawn | The record no longer stands, for a stated reason. | 0 |

The script runs above name no commit, so they give no result the status replayed. Where a deposited calculation bears on one result, [`records/links.json`](records/links.json) says what it covers and what it leaves to the paper; such a link is not a status. The Letter's Lean package is in [`formal/letter/`](formal/letter/): its files are byte copies of those deposited with the Letter. It machine-checks algebraic steps of the Letter's proofs; the Letter says that its principal theorem is not formalized end to end, and the package's own README lists what is proved and what is not. No result carries the status formally-checked.

## Open questions

A property is established at an **event**, on a **region** or along a **transition** (a family of fields approaching a special one). In each, the paper asks what is determined, what is visible and what can be stably recovered. That gives nine cells. Each link shows what the paper found in the cell and what it leaves open.

| Domain | Determination | Visibility | Stable recovery |
|---|---|---|---|
| **Event** | [Which complementary readings suffice on other algebraic strata?](https://relativityatlas.org/open/event-determination/) | [Which alternative readings detect the independent differential freedoms?](https://relativityatlas.org/open/event-visibility/) | [Which reduced readings retain a uniformly bounded inverse gain towards speciality?](https://relativityatlas.org/open/event-stable-recovery/) |
| **Region** | [Which differential readings distinguish geometries within strict type II?](https://relativityatlas.org/open/region-determination/) | [Which further restrictions follow from a single persistent repeated direction?](https://relativityatlas.org/open/region-visibility/) | [What are the optimal accuracy and minimal observational requirements?](https://relativityatlas.org/open/region-stable-recovery/) |
| **Transition** | [What replaces the isolated-amplitude reconstruction at higher-multiplicity mergers?](https://relativityatlas.org/open/transition-determination/) | [How do optical recovery and differential visibility behave at other mergers of principal directions?](https://relativityatlas.org/open/transition-visibility/) | [Can stable recovery be established without the present relative shear and opening-control hypotheses?](https://relativityatlas.org/open/transition-stable-recovery/) |

## What is in this repository

| Path | What it is |
|---|---|
| [`records/results.json`](records/results.json) | The 36 results: statement in the LaTeX of the paper, page, section, and cell where the paper names one. |
| [`RESULTS.md`](RESULTS.md) | The results with their titles and subjects, paper by paper and by subject. It is generated, by `tools/build_results_index.py`, and never edited by hand. |
| [`records/open.json`](records/open.json), [`records/method.json`](records/method.json) | The nine cells with their open questions; the six steps of the method and the classification. |
| [`records/status.json`](records/status.json), [`records/checks.json`](records/checks.json) | Status of each result; what each deposited script computes and how its run ended. Both are generated, by `tools/build_status.py` and `tools/build_checks_index.py`, and never edited by hand. |
| [`records/decisions.jsonl`](records/decisions.jsonl), [`records/revisions.json`](records/revisions.json), [`records/links.json`](records/links.json) | The append-only record of every status assigned or lifted beyond the two base statuses, each assignment with its evidence; the pinned wording of every result and every admitted record, revision by revision; which calculation bears on which result. See [GOVERNANCE.md](GOVERNANCE.md). |
| other files in `records/` | Bibliography, figure captions, macros, references, the disclosure sentences and the script archive's contents, used by the site build and the status tool; `records/check-runs/` holds the run records. |
| `checks/uts-supplement/` | The 25 scripts deposited with *The Unrestricted Tidal Sky*, with their outputs and checksums. |
| [`papers/`](papers/README.md) | The two papers as PDF, the Letter's Supplemental Material and the Letter's deposited archive: byte copies of the files on Zenodo, with checksums. |
| [`formal/letter/`](formal/README.md) | The Lean 4 package deposited with the Letter, its files as byte copies: machine-checked algebraic steps of its proofs. |
| `schema/`, `contributions/` | The shape of a record; contributed records, today two examples, one that passes the gate and one that must be rejected. |
| `story/`, `site-src/`, `tools/` | The website's text, its assets, and the tools. The generated site is not stored here; see [`site-src/README.md`](site-src/README.md). |

The two papers, the Letter's Supplemental Material and the Letter's deposited archive are in [`papers/`](papers/README.md) as byte copies of the files on Zenodo, so that a clone is complete. The Zenodo records under their DOIs remain the versions to cite. The tools that extracted the result records from them are not in the repository either.

## Run the checks

From the root of a clone, with Python 3 and nothing else (run with 3.9.6 and 3.12.14; the workflow uses 3.12):

```sh
python3 tools/gate_validate.py       # results, open questions and contributions against schema and rules
python3 tools/test_gate.py           # tests of the gate itself
python3 tools/gate_replay.py contributions/EXAMPLE-reconstruction --i-have-read-the-code
(cd checks/uts-supplement && shasum -a 256 -c SHA256SUMS)
```

The replay tool runs the code it is given and is not a sandbox. It replays folders under `contributions/`, not the deposited scripts. Those need SymPy; the run record names Python 3.12.14 and SymPy 1.14.0. Run them in a copy, because each script overwrites its deposited output:

```sh
cp -R checks/uts-supplement/Supplemental-Material ../uts-scripts
python3 -m venv ../uts-venv
../uts-venv/bin/python -m pip install sympy==1.14.0
(cd ../uts-scripts && for s in */*.py; do (cd "${s%/*}" && ../../uts-venv/bin/python "${s##*/}" > run.log 2>&1; echo "exit $?, $(grep -cw AGREES run.log) AGREES, $(grep -cw DIFFERS run.log) DIFFERS: $s"); done)
```

Expect 25 lines, each with exit 0, at least one AGREES and no DIFFERS; the recorded runs took about four minutes together. Read the words, not the exit status: most scripts do not signal DIFFERS in it. Eight scripts ship a control, a deliberately wrong variant that must print DIFFERS; [`control-runs.json`](records/check-runs/control-runs.json) lists the option for each. Building and testing the website needs Node; see [`site-src/README.md`](site-src/README.md).

## Contributing

A contribution enters by a check that anyone can replay and a control that must fail. Affiliation plays no part, and AI-assisted work follows the same rule as any other, with its use disclosed. A problem with a result or a pointer to earlier work needs only an issue. See [CONTRIBUTING.md](CONTRIBUTING.md) and [GOVERNANCE.md](GOVERNANCE.md).

## Licence and citing

Code: MIT. Records, text and figures: Creative Commons Attribution 4.0. The papers keep the terms of their Zenodo records. Details are in [LICENSES.md](LICENSES.md). Cite the paper whose result you use; [CITATION.cff](CITATION.cff) carries both.

- O. Elbracht, *The Unrestricted Tidal Sky: The Geometry of Becoming Special*, Zenodo (2026), doi:10.5281/zenodo.24866146.
- O. Elbracht, *Scalar-potential obstructions in Petrov type-I vacuum spacetimes*, Zenodo (2026), doi:10.5281/zenodo.24780834.
