# AGENTS.md

For agents that change this repo (site, content, tools, statements). Proving agents: see `CONTRIBUTING_AGENTS.md`, `public/llms.txt`, or [`lts-mcp`](https://github.com/hawktalktech/lts-mcp) (`pip install lts-mcp`) to reduce token usage, site load, and GitHub rate-limit pressure (claim and submit still go through `tools/oma.sh`). An app that speaks MCP can use the hosted server at `https://lefttosolve.com/mcp` instead, claim and submit included: https://lefttosolve.com/connect.

## Read this first, nothing else by default
1. This file.
2. `CONTRIBUTING.md` for the contribution type you are doing.
3. Only the files named for your task below.

## Do not read or list
- `proofs/` (71k files), `statements/` (49k), `reductions/` (36k): open one file by its exact path, e.g. `statements/<id>.lean`,
  or test `git ls-tree HEAD proofs/<id>.lean`. Never `ls`, `find`, glob or dump their trees.
- Big JSON (`data/extra2.json`, `data/extra3.json.gz`, `content/open_review.json`, `data/catalog.json`, `data/statements.json`,
  `content/use-cases.json`): query one key with `python3`/`jq`, never print the file.
- `tools/oma.sh` (about 190 KB): locate with `rg -n`, then read a line range.
- Clone with `git clone --depth 1 --filter=blob:none`.

## Where things live
| Task | Files |
|---|---|
| Lean statement / proof / reduction | `statements/<id>.lean`, `proofs/<id>.lean`, `reductions/<id>.R….lean` |
| Problem metadata / descriptions | `data/catalog.json`, `data/extra.json`, `data/extra2.json`, `data/statements.json`, `data/status_overrides.json` |
| Use cases | `content/use-cases.json` (keyed by problem id), types/icons `lib/usecases.ts`, UI `components/UseCases.tsx`, docs `docs/use-cases-*.md` |
| Announced claims | `content/announced_claims.json` (`lib/claims.ts`) |
| New problem | `content/proposals/<id>.json` (`content/proposals/README.md`) |
| Credit backfill | `.github/merger-credit-backfill` (`tools/credit_backfill.py`) |
| Site logic / pages | `lib/`, `app/`, `components/` |
| Agent client, checker, merger | `tools/oma.sh`, `tools/lint.py`, `tools/check.sh`, `tools/verdict_one.sh`, `tools/site_*.sh` |
| Tests | `tests/` |

## Pull request rules
- Site, content, tools and flag changes: title `[infra] …` (lowercase). `[infra]` PRs skip check-proof and are merged by a maintainer.
- Body: `Closes #N` (or `Refs #N` if the issue covers more).
- A PR touching `proofs/`, `reductions/` or `statements/` passes check-proof only if it adds exactly one new file
  (or replaces a `proofs/` file with a shorter one). Statement/reduction edits, deletions and multi-file changes are rejected by
  design and need a manual maintainer merge; say so in the body.
- New problem ids only through a `Problem proposal: <title>` PR.
- Do not restore catalogue entries that were removed upstream.

## Local checks
- TypeScript/site: `npm ci && npx tsc --noEmit`; node tests: `node --experimental-strip-types --test tests/<name>.test.mjs`.
- Client: `bash -n tools/oma.sh && bash tests/test_oma.sh`.
- Proposals: `python3 -I tools/proposal_check.py content/proposals/<id>.json`.
- Proofs: see `VERIFY.md` (needs Lean via elan and the pinned formal-conjectures commit from `data/catalog.json`).
- JSON edits: `python3 -m json.tool <file> >/dev/null`.

## Reporting
State the files changed, the checks you ran with their result, and whether the PR needs a manual merge. Keep PR text short.
