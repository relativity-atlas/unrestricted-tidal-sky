<!-- One contribution folder per pull request: contributions/<slug>/ with card.json, argument, check, expected record. Change nothing outside that folder; the workflow refuses the pull request otherwise. -->

Merging records the status "stated" only: the card is well-formed. It says nothing about whether the statement is true.

- [ ] `id` is `proposed-<slug>`, `kind` and `title` are set
- [ ] `statement` is one exact statement
- [ ] `hypotheses`: each an explicit sentence
- [ ] `held_fixed`: frame, normalisation, branch, region, class of spacetimes, and whatever else is held fixed
- [ ] `targets`: the result cards or open cells it bears on
- [ ] `sources`: every premise has an exact locator
- [ ] `argument`: the text file is in the folder
- [ ] `check`: script, command, expected record, runtime limit, pinned dependencies
- [ ] `controls`: at least one must-fail control, with the reason it must fail, its exit code (`exit`) and the fields it changes (`differs_in`)
- [ ] `limits`: what the check does not cover
- [ ] `falsifier`: what observation would refute the statement
- [ ] `ai_use`: tools, what for, how the output was checked
- [ ] `contributor`: name or handle and credit line
- [ ] `licence_agreement`
- [ ] `python3 tools/gate_validate.py contributions/<slug>` passes
- [ ] I ran `python3 tools/gate_replay.py contributions/<slug> --i-have-read-the-code` and it passes
