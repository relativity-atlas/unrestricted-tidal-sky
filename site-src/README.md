# Site sources

The website relativityatlas.org is generated from `records/`, `story/` and `site-src/assets/`. The generated site is not in the repository: edit the sources, not the output.

## Build

Needs Python 3 and Node (the workflow uses Python 3.12 and Node 26). No packages to install. Run from the repository root:

```sh
python3 tools/build_site.py
```

This writes the site to `site/` and the build reports to `site-build-report/`; git ignores both. `--out` names another folder and `--date YYYY-MM-DD` prints a build date on the pages. `python3 tools/build_site.py --help` lists the other options. The repository address and the issue form already have the right defaults.

If the run records in `records/check-runs/`, the result records, the disclosures or `records/links.json` changed, regenerate the derived records first. A changed statement needs a new revision before anything else (`python3 tools/new_revision.py ID --reason "..."`); that tool and `tools/decide.py` regenerate the status file themselves. These two need Python only and rewrite `records/checks.json` and `records/status.json`:

```sh
python3 tools/build_checks_index.py
python3 tools/build_status.py
```

## Test

```sh
python3 tools/test_site.py
python3 tools/test_browser.py
```

Both build their own temporary copy of the site, which needs Node. To test an existing build, set `ATLAS_SITE` to its folder. `tools/test_browser.py` also needs Chrome or Chromium; a test whose tool is missing is reported as skipped. The workflow runs the first and not the second.
