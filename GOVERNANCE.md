# Governance

This repository is the public workbench of one research framework. It is maintained by its author. It is not a journal and it does not referee.

## The rule

**A contribution is admitted by a check, not by an opinion.** What enters is a record: one exact statement, its hypotheses, its sources by exact place, a check that replays, a control that must fail, its limits and an AI-use disclosure. The fields are fixed in [`schema/contribution.schema.json`](schema/contribution.schema.json) and explained in [CONTRIBUTING.md](CONTRIBUTING.md). The rule is the same for everyone, with or without AI tools.

## What a merge means

A merge means the record is complete and well-formed. It carries the status **stated**. It does not mean the statement is true, new or endorsed.

A merged record is a proposal until the maintainer admits it. Admission is a second, separate act, and the tool refuses it without a replay record in the repository that shows a passing run for the folder as it is: the main run ended with exit code 0 and reproduced the expected record (`STATUS`, `values` and any further field the card names), and every control failed in the way the card says. The tool reads that record; it does not run the check itself (`tools/gate_replay.py`, then `tools/new_revision.py --replay`). Admission pins the record's wording as revision 1, stores which replay record it rests on, and lists the record on the site's page of contributed records, with its credit line and the results it bears on. Admission says that the check ran as the card describes. It does not say that the statement is true, new or endorsed. The two examples under `contributions/` can never be admitted.

The folder of an admitted record is frozen at its latest recorded replay. Any change to a file inside it (files under `__pycache__` aside), to the wording, the argument, the check script, the expected record or the controls, makes the validator fail until the change is undone or a new revision is recorded with a passing replay record of the folder as it then is. The validator checks the replay record of the latest revision again on every run over the whole repository; it does not check the replay records of earlier revisions again.

The automated gate shows only that the parts of a record are present and well-formed. It does not show that the script tests the statement, or that a source says what the record says it says.

## Statuses

Statuses are defined in [`schema/status.json`](schema/status.json). Each one names an action, and every status except **stated** requires evidence. For **stated**, the record itself is the evidence.

Every status beyond **stated** and **checked-as-disclosed** exists only as a line in [`records/decisions.jsonl`](records/decisions.jsonl). That file is append-only and is written by `tools/decide.py`: each assignment says who decided, when, about which revision of which record, and on what evidence; each lift says who, when and why. [`records/status.json`](records/status.json) is generated from it. The validator refuses a status file that differs from what the decisions yield and an assignment without the evidence its status requires. For a status in force other than **disputed** it also refuses a path that the status requires as evidence (`file`, `script` or `record_path`) when that path is not in the repository; a web address given there is accepted unchecked. A status is taken back by a second line that lifts it, with a reason; both lines stay, and the record's page shows them under its history.

| Status | Meaning |
|---|---|
| stated | The record is complete and well-formed. |
| checked-as-disclosed | Checked by the methods that the paper's own disclosure describes. Only for results of a paper that prints such a disclosure, and it says no more than that disclosure says. |
| replayed | The maintainer ran the check and every control in isolation at a named commit; the check reproduced its expected record and every control failed in the way its card says. The decision names what the run covers. |
| second-engine | Reproduced by an independently written check. |
| formally-checked | A named statement is machine-proved; the record lists the premises that are not formalized. |
| read-by-human | A named reader, a date and the scope of the reading. |
| disputed | An objection to the record is open under a named issue. |
| withdrawn | With the reason and, where there is one, the successor. |

There is no status meaning "reviewed", "verified" or "accepted". The 36 results of the two papers carry **stated** and **checked-as-disclosed**, and no other status. Every other status is earned the same way by any record. A contributed record may carry no status or **stated** only; the validator refuses any other.

## Who decides what

- **The maintainer** decides whether a record is complete, replays checks, and assigns every status beyond **stated** from the evidence. The maintainer may refuse a record whose check does not test its statement. The maintainer does not decide whether a statement is true.
- **Anyone** may open an issue against any record, including the results of the two papers. An issue with a named result or admitted record, place and reason is recorded by the maintainer as **disputed**, with the address of the issue. A proposal that is not yet admitted carries **stated** at most and has no entry in the status file; an objection to it stands in its pull request. The record's page shows this above the statement until the objection is resolved in the open. It is then lifted with a reason, and the objection and its outcome stay in the record's history. A new wording of the record does not remove an open objection.
- **Contributors** keep the credit for their records. Authors of cited work have no role here by virtue of being cited.

## Changes to a record

A statement is never edited silently. The wording of every result and of every admitted record is pinned by a checksum in [`records/revisions.json`](records/revisions.json): for a result its statement as printed, together with the definitions of the macros listed for it in `macros_used` (where a statement refers to the hypotheses of another result, the reference is pinned and the other result has its own pin); for a contributed record its kind, title, statement, hypotheses, what it holds fixed, its targets, sources, limits, falsifier, AI-use statement and credit line. The validator fails when a wording differs from its pin. A change is made as a new revision with a reason (`tools/new_revision.py`); for an admitted contributed record every revision also needs a passing replay record of the folder as it then is, and a revision may leave the wording as it was when only a file of the folder changed. The tool only adds: every pinned field of every earlier revision stays in that file. The record's page shows the earlier statement, and for a contributed record also its earlier hypotheses and what it held fixed, with the date and the reason. An earlier statement is displayed with the present macro definitions; for a result, where a listed macro changed, the stored revision holds the earlier definition. Statuses that a decision assigned to an earlier revision move to the history and must be assigned again; **stated** and, for a result of the papers, **checked-as-disclosed** are set on the new revision automatically; an open objection stays in force.

These tools do not see everything. They cannot see a change that rewrites a wording together with its pin, a line of the decisions file that was edited or removed together with a rebuild of the status file, a replay record typed by hand, or a commit named in a replay record that is not the tree that was run. The history of the repository shows the first two. The last two rest on the maintainer who made the decision, and the decision carries a name for that reason.

## Links between calculations and results

[`records/links.json`](records/links.json) says which deposited calculation bears on which result: what the calculation covers, what it leaves to the paper, and why it is listed there. A link is not a status and changes none.

## Code safety

Contributed check scripts are never run automatically. They are read first, then replayed without credentials in an isolated environment. The replay tool by itself is not a sandbox.

On a pull request the workflow does run the repository's own tools and tests as the pull request has them, with read-only access to the repository. Changed tools and tests are therefore run before the change is merged, except the parts that execute a check script. A check script is different: on a pull request no contributed or changed check script is executed, so a green pull request says nothing about what such a script does. Unasked, the workflow runs one check script only: that of `contributions/EXAMPLE-reconstruction`, inside its tests, and only on the main branch; a change to it therefore runs for the first time after the merge. Every other check script runs when the maintainer replays it. Whoever merges reads every new or changed check script first.

A pull request that adds a contribution may change one folder under `contributions/` and nothing else; the workflow refuses it otherwise. The refusal does not apply to a pull request from a branch of the repository itself, which only an account with write access can make: it may change an example together with the tools the example illustrates, and gets a warning instead. A pull request from a fork is always held to the rule. Statuses, pins, result records, tools and the workflow are changed by the maintainer only. These checks run from the pull request's own copy of the tools and of the workflow, so a pull request that changes those can switch a check off. A passing run therefore says nothing about changes outside a contribution folder; they are read before a merge, and the main branch accepts a merge only when the workflow's jobs have passed.

## What this is not

There is no editorial board, no appeal panel and no promise of review time. If independent readers join, their readings will be recorded as **read-by-human** under their names. If the project grows beyond one maintainer, this file will say who holds which role before that takes effect.
