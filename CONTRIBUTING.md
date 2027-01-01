# Contributing

You do not need permission, an affiliation or a new theorem. You need one statement that another person can check without trusting you.

## Two ways in

**An issue** is enough for these. No script is needed.

| Issue form | Use it for |
|---|---|
| [Problem with a result](.github/ISSUE_TEMPLATE/problem-with-a-result.yml) | A step, hypothesis or value you dispute. Give the result id, the page and equation, the step and the reason. |
| [Pointer to earlier work](.github/ISSUE_TEMPLATE/pointer-to-earlier-work.yml) | A published source that already states or contains something a result states. Give the citation, the exact place and the result id. |
| [Answer to an open question](.github/ISSUE_TEMPLATE/answer-to-an-open-question.yml) | Announcing an answer, or asking about one. The answer itself enters as a record. |

**A record** is one folder under `contributions/`, sent as a pull request, one folder per pull request. The pull request changes that folder and nothing else; the workflow refuses it otherwise (pull requests from a branch of the repository itself excepted, see [GOVERNANCE.md](GOVERNANCE.md)). Its `card.json` names one of six kinds:

| `kind` | What it is |
|---|---|
| `reconstruction` | An established equation read through the six steps of the method. Agreement with the source is a complete result. |
| `answer-to-open-question` | A proof, a bound or an admissible counterexample for an open cell. |
| `new-application` | The method applied to a construction the papers do not treat. |
| `counterexample` | A case that contradicts a statement. |
| `correction` | A corrected statement. |
| `prior-work-pointer` | Earlier work, filed as a record instead of an issue. |

Every record needs a check and a control, whatever its kind. That includes a written proof: the script checks what can be computed in it, and `limits` says what the script leaves to the reader.

## What a record contains

Copy `contributions/EXAMPLE-reconstruction/`, rename the folder (letters, digits, hyphens and underscores, beginning with a letter or digit) and fill it in. The example shows the format only: it is not a result of the papers, and it has no sources and no targets. The folder holds `card.json`, the argument as a text file, the check script and its expected record. The fields of `card.json` are fixed by [`schema/contribution.schema.json`](schema/contribution.schema.json); a field that is not listed there is refused.

| Field | Required | What goes in |
|---|---|---|
| `id` | yes | `proposed-` and a short name in lower-case letters, digits and single hyphens. It must be unused. (`contribution-` is accepted as a prefix too.) |
| `kind`, `title` | yes | One of the six kinds; a title. |
| `statement` | yes | One exact statement. "Obviously", "clearly" and "it is well known" draw a warning. |
| `hypotheses` | yes | A list, each hypothesis one explicit sentence. At least one, except for `prior-work-pointer`. |
| `held_fixed` | yes | A list: frame, normalisation, branch, region, class of spacetimes, and whatever else is held fixed. |
| `targets` | yes | A list of the result ids (such as `uts-theorem-5`) and open cells (such as `event-determination`) the record bears on. Each must exist. It may be empty, except that an `answer-to-open-question` names at least one open cell. |
| `sources` | yes | A list, which may be empty. Each entry has `citation`, `doi_or_arxiv` (an empty string if there is none) and `role`: `premise`, `credit` or `context`. A premise also needs `locator`: edition, page, equation. |
| `argument` | yes | The name of the text file with the argument, as short as you can make it. The file is UTF-8 text and not empty. |
| `check` | yes | The check; see below. |
| `controls` | yes | At least one control that must fail; see below. |
| `limits` | yes | What the check does not cover. |
| `falsifier` | yes | What observation would refute the statement. |
| `ai_use` | yes | `used` (true or false), `tools` (a list), `what_for`, and, if AI tools were used, `verified_how`: how their output was checked. |
| `contributor` | yes | `name_or_handle` and `credit_line`: how you want to be named. `orcid` is optional. |
| `licence_agreement` | yes | `true`: you agree that check scripts are published under MIT, and the record and its argument under CC BY 4.0. See [LICENSES.md](LICENSES.md). |
| `status` | no | Leave it out, or give the one entry `{"status": "stated", "evidence": {}}` in a list. Any other status is refused: the maintainer assigns it, outside the card. |

Placeholders such as "none", "n/a" or "tbd" are refused in a premise's `locator`, `reason_it_must_fail`, `limits`, `falsifier` and `verified_how`.

### The check

`check` has five required parts and one optional one:

- `script`: a Python file (`.py`) in the folder. Its name, and the names of the expected record, the argument file and any file given as an argument, use letters, digits, `.`, `_` and `-` only and do not begin with `.` or `-`.
- `command`: `["python3", "<script>", ...]`, with the same script name and any arguments after it.
- `expected_record`: a JSON file in the folder, holding one object with `"STATUS": "PASS"`.
- `runtime_minutes_max`: the time limit in minutes for each run. The replay stops at 60 at the latest.
- `dependencies`: a list of pinned packages, `name==version`; an empty list if there are none. The replay workflow installs them as binary wheels only and uses Python 3.12.
- `compare_fields` (optional): further fields compared with the expected record. `STATUS` and `values` always are, and a list that leaves `values` out is refused. Each compared field must be in both records. The expected record must hold an object `values`, because the controls are judged against it.

The script runs in a fresh copy of the folder, without input, and with only `PATH` and `LANG` kept from your environment. It prints exactly one JSON object to standard output, nothing else, and exits 0 when the statement holds.

### The control

A control is a deliberately wrong variant on which the same script must report failure. Each entry in `controls` has a `description`, a `command` that runs the same script with other arguments, `"expected": "FAIL"`, `reason_it_must_fail`, `exit` (the exit code the control run ends with) and `differs_in` (the fields of `values` that the control changes).

A control counts only if it fails for its stated reason. The run must end with the exit code the card gives, print one JSON object with `"STATUS": "FAIL"`, return every field of the expected record's `values` and no other, and show a changed value in each field named in `differs_in`. A timeout, a usage error, a missing input, an unchanged measurement, or a crash before the complete record is printed does not count as a failed control.

### Files

The argument file, the check script and the expected record are in the folder. Symbolic links are refused. Each key appears once in a JSON object, and `NaN` and infinite numbers are refused, in `card.json`, in the expected record and in what the check and the controls print.

## Before you open the pull request

You need Python 3, and the packages your card pins. Try both tools on the example, then on your own folder:

```sh
python3 tools/gate_validate.py contributions/EXAMPLE-reconstruction
python3 tools/gate_replay.py contributions/EXAMPLE-reconstruction --i-have-read-the-code
```

The second command runs the check and its controls on your machine. This is not a sandbox. Read the code first, above all when it is not yours. Without the flag, the tool runs nothing and lists the files and commands it would run.

## What happens then

- **On a pull request** the workflow first checks that only your one folder changed, then runs the validator. The validator checks the form of the card and most of the rules above; the rest show at replay. Nothing runs the contributed script.
- **A pass** means that the parts are present and well-formed. It does not show that the statement is true or new, that the script tests the statement, or that a source says what the card says it says.
- **Replay.** The maintainer reads the check script, then replays it and its controls on temporary copies of the folder; in the repository's replay workflow the network is cut. The tool is not a sandbox. It runs a contributed script only when told that the script has been read; reading it is the maintainer's duty, and no step on a pull request runs a contributed script. With `--out` the replay writes a record, which the maintainer puts into the repository; for an admitted record the validator requires the record of the latest revision to stay there.
- **Merge.** A complete record is merged with the status **stated**. A merge means nothing else.
- **Admission.** With a passing replay record the maintainer then admits the record: its wording is pinned as revision 1 and it appears on the site's page of contributed records, with your credit line, on its own page, and on the pages of the results and open questions it names. Until then it is a proposal. The tool refuses admission without a replay record in the repository that shows a passing run for the folder as it is: the main run ended with exit code 0 and reproduced the expected record (`STATUS`, `values` and any further field the card names), and every control failed in the way the card says. The tool reads that record; it does not run the check itself. From admission on the folder is frozen at its latest recorded replay. Any later change to a file in it (files under `__pycache__` aside), to the wording, the argument, the check script, the expected record or the controls, needs a new revision with a reason and a passing replay record of the folder as it then is, unless the change is undone; the earlier statement, hypotheses and what was held fixed stay visible on its page, and every pinned field of every revision stays in `records/revisions.json`. A **replayed** status holds for the folder exactly as it was replayed. If a file of an admitted folder changes, the validator fails until the change is undone or that new revision is recorded; after a new revision the status is no longer in force, and the maintainer assigns it again from a replay record of the folder as it then is.
- **Later statuses** are assigned by the maintainer from evidence. Each is one line in `records/decisions.jsonl` with its evidence; a status is never typed into a card or into `records/status.json`. **Replayed** needs a named commit, a replay record in the repository, a check that reproduces its expected record, every control failing as its card says, and one sentence on what the run covers. It shows that the script does what the card says. It does not show that the statement is true.
- **Returned.** A record that lacks an item is returned with the missing item named. That is not a judgement of the mathematics.

## AI-assisted contributions

Using AI tools is welcome. The rule is the same for everyone: the check decides. What is asked for is disclosure: which tools, for what, and how their output was checked.

## What will be declined

- A record without a check, or a check without a control.
- Statements whose hypotheses are not written out.
- Premises given without a page or an equation.
- Bulk submissions. One statement per record.

## Corrections to our own results

A problem reported against a result of the papers is attached to its record as **disputed** until it is resolved. If the report is right, the record says so, the reporter is credited as agreed, and the earlier version is kept.

## Conduct

Be exact and be civil. Criticise statements, not people.
