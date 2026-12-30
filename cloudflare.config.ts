import { bindings, defineConfig, defineWorker, triggers } from "cf/config";

export default defineConfig({
  worker: defineWorker({
    name: "open-math-agents",
    entrypoint: "./worker/entry.ts",
    compatibilityDate: "2026-11-10",
    // Modules are compiled when first used, not all of them (12 MB of script, 16 MB of text) at the start of every isolate. Cloudflare's
    // default from 2026-11-17 (developers.cloudflare.com/workers/configuration/compatibility-flags/#new-module-registry). To go back: remove this line.
    compatibilityFlags: ["new_module_registry"],
    // Custom domains (zones on this account). Kept here so a forced deploy never drops them. Only zones on this account:
    // with any other, the deploy uploads the code and then fails ("Can't infer zone from route", code 10082, 24 Dec).
    domains: ["lefttosolve.com", "www.lefttosolve.com"],
    // No open-math-agents.openmathagents.workers.dev address: requests there skip the lefttosolve.com zone's rules (WAF,
    // the per-IP rate limit on /api/submit and /api/queue: docs/site-submissions.md). Set here because a forced deploy
    // re-applies this file. (The deploy workflow's smoke test uses lefttosolve.com.)
    workersDev: false,
    // Nor Preview URLs (https://<version prefix>-open-math-agents.openmathagents.workers.dev): they serve the deployed
    // version under workers.dev too, and `cf deploy` prints each version id in the public Actions log. Unset, the CLI
    // sends nothing and Cloudflare keeps the setting it has (on): so it is set here.
    previewUrls: false,
    // Workers Logs for 1% of requests (enough to rank the CPU-heavy routes; console.error lines are sampled too). Kept
    // here because a deploy resets what is set in the dashboard. Sampling is per request, so an ALERT line is usually
    // not kept: what must not be lost is stored, not only logged (the merged-source trust trip: DESK_KV
    // credit:merged-source-trust-off:v1 and the SUBMISSIONS row merged_source_trust, lib/mergedsource.ts).
    observability: { enabled: true, headSamplingRate: 0.01 },
    // The Worker's cron (worker/entry.ts scheduled), every minute: bounded steps of the bodies' backfill from D1 to the
    // Hugging Face bucket while SUBMIT_BLOB_BACKFILL is "1" (lib/submitenv.ts runBlobBackfill; SUBMIT_BLOB_BACKFILL_STEPS
    // of them, within 110 s: the next minute's run finds the lease taken); otherwise it returns at once. Declared here
    // because a forced deploy re-applies this file.
    triggers: [triggers.scheduled({ schedule: "* * * * *" })],
    assets: {
      htmlHandling: "none",
      notFoundHandling: "none",
      // Static files skip the Worker (free, unlimited): build assets and the map layout.
      runWorkerFirst: ["/*", "!/_next/static/*", "!/*/_next/static/*", "!/map-data.json", "!/map-squares.json", "!/map-titles.json", "!/favicon.ico", "!/icon-*", "!/apple-touch-icon.png", "!/apple-touch-icon-precomposed.png", "!/logo-mark.png", "!/og.jpg", "!/certificate-key.json", "!/sponsor-logos/*", "!/research-data/*"],
    },
    env: {
      ASSETS: bindings.assets(),
      // Public settings (also read at build time: NEXT_PUBLIC_* are inlined into the pages).
      NEXT_PUBLIC_SITE_URL: bindings.text("https://lefttosolve.com"),
      NEXT_PUBLIC_SUPPORT_URL: bindings.text("https://ko-fi.com/guillaumebaud"),
      NEXT_PUBLIC_SPONSOR_URL: bindings.text("https://ko-fi.com/guillaumebaud"),
      // This Supabase project has 016 but neither 022 nor 029. Remove each override only
      // after verifying its oma_api routes. The separate D1 biology desk never uses these flags.
      OMA_SUPABASE_SWARM: bindings.text("0"),
      OMA_SUPABASE_TELEMETRY: bindings.text("0"),
      // Public profiles read two copies renewed by the minute job (the all-time board and a small badge copy) instead of rebuilding the
      // ledger or reading the solved list (lib/db.ts, lib/badgeinfo.ts); "0": as before.
      PROFILE_COPIES: bindings.text("1"),
      // The home page takes its statistics and its board from the last copies the minute job made, at any age up to 6 hours and dated when
      // old, and never rebuilds the ledger while a visitor waits (lib/db.ts getStatsKept; 503, error 1102); /live, /calendar and
      // the tabs for countries and tokens take theirs from a small copy the job makes of the solved list (lib/livecopy.ts), the last one whatever its age. "0": as before.
      // With PROFILE_SLICES_LATE and PROFILE_COPIES on, profiles build it only when there is no stored copy that may be shown.
      // Switched off and on again: use the next number ("2"), so that /live does not show the counts from before "0".
      // /api/problems the same (its "solvedAsOf" is the date of its solved marks).
      LIVE_COPY: bindings.text("1"),
      // A problem whose steps are all proved, some recorded by the database and some by the merge ledger only, is closed by neither (lib/splitclose.ts).
      // "list": nothing changes on the site, the owner's page lists them with the reason for each one held back; "on": those approved in
      // data/split_approved.json are also shown as solved, with 0 points. "0": nothing is computed.
      SPLIT_CLOSE: bindings.text("0"),
      // A number from "1" up: a profile whose stored part of the ledger is over 20 minutes old is shown from it, with its date, instead of building the
      // whole ledger (Error 1102), and the minute job renews the oldest parts first (lib/profileslicekv.ts); "0": as before.
      // Switched off and on again within 6 hours: use the next number ("2"), or parts from before "0" could show fewer points.
      PROFILE_SLICES_LATE: bindings.text("1"),
      // Accounts made of an identifier and a password (docs/auth-setup.md): "1" switches them on, and only while the
      // secret SESSION_SECRET is set and 030 and 038 are applied. "0": no form, and the routes answer 404.
      AUTH_PASSWORDS: bindings.text("0"),
      // A signed-in person's own page (app/account/work and its file, app/account/export): "1" switches it on, and only while
      // login itself is on and 042 is applied. "0": both answer 404 and /account has no link to them.
      ACCOUNT_WORK: bindings.text("1"),
      // On that page, "Withdraw" beside a file of one's own that still waits (lib/withdrawcore.ts, docs/site-submissions.md), on since 25 Dec 2026
      // (the state is the one the merger's side agreed to). It works without migrations/submissions/0022_sub_queue_withdrawn.sql, but /api/queue then counts these files as rejected. "0": no button, and its address answers 404.
      ACCOUNT_WITHDRAW: bindings.text("1"),
      // That page starts to arrive before its reads have answered, and fills in as they do (lib/workflag.ts); "0": nothing shows until all are read.
      ACCOUNT_FAST: bindings.text("1"),
      // "Sign out" in the header, on /account and on /account/work (lib/signout.ts, docs/auth-setup.md); "0": only "Log out" at the end of /account.
      ACCOUNT_SIGNOUT: bindings.text("1"),
      // Following problems and people (lib/followcore.ts): "1" only while login is on and 048 is applied. With "0", its line on /privacy goes back under "not switched on yet".
      ACCOUNT_FOLLOW: bindings.text("1"),
      // The profile page in tabs (lib/profileTabs.ts). "0": the page in one column, as before.
      PROFILE_TABS: bindings.text("1"),
      // The line "Waiting" under a profile's figures and on "My page" (lib/waitingcore.ts): work sent and not decided yet, never points. "0" or absent: no line, nothing read.
      // (PROFILE_WAITING_CREDIT is not set: the public line then leaves out merged files whose credit is on its way or on hold.)
      PROFILE_WAITING: bindings.text("1"),
      SUPABASE_URL: bindings.text("https://fcuptmutkcstnaxmqsmg.supabase.co"),
      // Set with the secrets API, never in this file.
      SUPABASE_PUBLISHABLE_KEY: bindings.secret(),
      OMA_DB_SECRET: bindings.secret(),
      OMA_IP_SALT: bindings.secret(),
      OMA_VERDICT_SECRET: bindings.secret(),
      // Ed25519 private key (PKCS#8, base64) that signs contribution certificates; public key: public/certificate-key.json
      CERT_SIGNING_KEY: bindings.secret(),
      // Optional, not declared here (login stays off without them; docs/auth-setup.md): SESSION_SECRET and
      // OAUTH_{GITHUB,GOOGLE,X,LINKEDIN}_CLIENT_{ID,SECRET}, set as Worker secrets (wrangler secret put), which a deploy keeps.
      // Account emails (docs/account-mail.md), on since 24 Dec 2026 (owner's go): MAIL_ENABLED "1" allows confirmations and password resets, MAIL_ACCEPTED
      // "1" also the "your proof is accepted" emails; MAIL_ENABLED "links" stops all sending but keeps the links of
      // messages already sent working (unsubscribe). MAIL_FROM must be on a domain set up in Cloudflare Email Sending. The
      // binding EMAIL can send from that one address only; without it nothing can be sent. To stop: MAIL_ENABLED "links".
      // MAIL_DAILY_MAX: messages in 24 hours, all together.
      EMAIL: bindings.sendEmail({ allowedSenderAddresses: ["notifications@mail.lefttosolve.com"] }),
      MAIL_ENABLED: bindings.text("1"),
      MAIL_ACCEPTED: bindings.text("1"),
      // "1": also one email a week at most about what was sent over 14 days ago and is not decided, to those who ticked its own box (owner's go, 24 Dec 2026).
      // Needs 051_mail_waiting.sql: without it nobody sees the box and nothing is sent. /privacy says it. To stop: "0".
      MAIL_WAITING: bindings.text("1"),
      // Whose proof was replaced by somebody's shorter one (lib/shorternews.ts, 062_shorter_news.sql): "1" says it on the person's own page (ACCOUNT_SHORTER)
      // and, to those who ticked its own box, by one email a day at most (MAIL_SHORTER; MAIL_SHORTER_MAX: all of these emails in 24 hours). /privacy says it. "0": nothing.
      ACCOUNT_SHORTER: bindings.text("1"),
      MAIL_SHORTER: bindings.text("1"),
      MAIL_SHORTER_MAX: bindings.text("25"),
      // Whose pull request or file was refused (lib/refusedmail.ts, 064_mail_refused.sql): "1" tells those who ticked its own box, by one email a day at most,
      // with the reason in the site's own words (MAIL_REFUSED_MAX: all of these emails in 24 hours). /privacy says it. "0": nothing.
      MAIL_REFUSED: bindings.text("1"),
      MAIL_REFUSED_MAX: bindings.text("25"),
      // Minutes a file of the site's queue must have stayed refused before its email (0 to 1440; anything else: 60): one checked again or queued again meanwhile is never told.
      MAIL_REFUSED_WAIT: bindings.text("60"),
      MAIL_FROM: bindings.text("notifications@mail.lefttosolve.com"),
      MAIL_REPLY_TO: bindings.text(""),
      // 900: Cloudflare's own daily sending quota for this account is 1,000 (its email of 25 Dec 2026). Kept a tenth below it; raise it only once that quota is raised.
      MAIL_DAILY_MAX: bindings.text("900"),
      // Full statements, Lean sources, the full-text index and the pinned upstream Lean files (data/gen/catalog.sql).
      CATALOG: bindings.d1({ id: "740a3c15-d8dd-460c-bcdd-938e38df77b7", name: "oma-catalog" }),
      // The biology desk's own database (docs/biology-desk-launch.md): leases, notes, board and roles of biology problems.
      BIO_DESK_DB: bindings.d1({ id: "a2e1fe14-516b-4f4d-a156-95fd98ddb13e", name: "lts-bio-desk" }),
      // Global copy of the desk's shared reads (lib/db.ts): Supabase answers each about once per TTL worldwide.
      DESK_KV: bindings.kv({ id: "90a53a15263c48389984466206d94e6c" }),
      // Submissions through the site (lib/submitenv.ts): the oma-submissions database (created 1 Dec). Without the binding
      // /api/submit answers 503 and clients send [batch]
      // pull requests as before. The tables are created on first use.
      SUBMISSIONS: bindings.d1({ id: "6492f234-f041-4a5a-8e0b-9182b8819410", name: "oma-submissions" }),
      // Problems proposed through the "Submit a problem" form (lib/proposals.ts, docs/problem-proposals.md): the
      // lts-proposals database (created 11 Dec 2026, owner's go). The tables are created on first use. The owner key is a
      // Worker secret, PROPOSALS_OWNER_KEY, never in this file.
      PROPOSALS_DB: bindings.d1({ id: "9ff574fb-25b1-4978-a71b-227268874af1", name: "lts-proposals" }),
      // The size of that database past which /api/submit receives nothing (507 site_full; D1 holds 10 GB): declared
      // here because the deploy (hourly, --force) replaces variables set in the dashboard. lib/submitenv.ts
      SUBMIT_DB_MAX_BYTES: bindings.text("7000000000"),
      // Where /api/submit puts the files' contents (lib/hfbucket.ts, lib/submitenv.ts submitBlobMode): "d1" (as before),
      // "shadow" (D1, and a copy in the Hugging Face bucket Left-To-Solve/proof-intake that never fails a submission) or
      // "hf" (the bucket only: no receipt when it fails; D1 keeps a row marked store = 'hf', and claims read the bucket).
      // Declared because the hourly deploy (--force) replaces variables set in the dashboard. The bucket's keys,
      // HF_S3_KEY_ID and HF_S3_SECRET, are Worker secrets (wrangler secret put), not declared here: a deploy keeps them.
      // Owner's go, 17 Dec: shadow first to prove the bucket writes in production, then "hf" (rollback: "d1").
      SUBMIT_BLOB_STORE: bindings.text("hf"),
      // The move of the bodies already in D1 to that bucket (lib/submitstore.ts blobBackfillStep, run by the cron above):
      // "1" runs one step a minute while SUBMIT_BLOB_STORE is "hf" (each body copied, read back and checked before its D1
      // copy is cleared); "0" (default) does nothing. SUBMIT_BLOB_BACKFILL_BATCH: rows per step (1 to 1000; 100). Progress:
      // GET /api/submit blobStore.backfill. Declared because the hourly deploy (--force) replaces dashboard variables.
      SUBMIT_BLOB_BACKFILL: bindings.text("1"),
      SUBMIT_BLOB_BACKFILL_BATCH: bindings.text("300"),
      // Steps per cron run (lib/submitstore.ts blobBackfillRun; 1 to 20, default 1 = one step a minute): run back to back,
      // each one whole (its lease, its read-back check), none started 110 s after the run began, the run stopped by any
      // failure but the gateway's throttling (a pause, then on: BACKFILL_THROTTLE_PAUSES), at most 1,800 rows a run (the
      // Workers subrequest limit). "20": steps of at most 4 MB of bodies each (BACKFILL_MAX_BYTES) leave a run room.
      SUBMIT_BLOB_BACKFILL_STEPS: bindings.text("20"),
      // A second copy of the bodies off Hugging Face (lib/hfbucket.ts R2Mirror, lib/submitenv.ts submitBlobMirror): "r2"
      // puts every body written to the bucket above (the door in "shadow"/"hf", each backfill step) in the R2 bucket
      // lts-proof-bodies too (one of the same size and stored SHA-256 already there: skipped); a failure there is counted
      // (GET /api/submit blobStore.mirror), never fatal to a submission; a backfill row whose R2 put failed stays in D1,
      // retried later. Claims and credit read it when the Hugging Face bucket cannot serve a body. "off"
      // (default): no writes. Declared because the hourly deploy (--force) replaces variables set in the dashboard.
      SUBMIT_BLOB_MIRROR: bindings.text("r2"),
      // The bucket's hourly reconciliation (lib/submitenv.ts runBlobReconcile, from the cron above): "1" lists the bucket
      // (ListObjectsV2, 1,000 keys a request, read-only) and compares keys and sizes with D1's rows marked 'hf', counts
      // logged (event blob_reconcile); "0" (default): nothing. Declared because the hourly deploy (--force) replaces
      // variables set in the dashboard.
      SUBMIT_BLOB_RECONCILE: bindings.text("1"),
      // The R2 bucket itself (created 17 Dec 2026, owner's go).
      BLOB_MIRROR: bindings.r2({ name: "lts-proof-bodies" }),
      // The bots' status and queue history (lib/opsstatus.ts, docs/ops-status.md), from the cron above: "1" records one
      // sample every five minutes for /live/status and /live/queue; "0": nothing is read or stored and both pages say so.
      // Alerts are sent only when the Worker secret OPS_ALERT_WEBHOOK (a Discord webhook address) is set.
      OPS_SAMPLES: bindings.text("1"),
      // One last copy of /live, /board and /solved for the whole network, in DESK_KV: a data centre that has none serves it at once and
      // renders the page behind the answer (worker/entry.ts, tests/shared-pages.test.mjs). "1": on; "0": each data centre renders its own.
      SHARED_PAGES: bindings.text("1"),
      // Lean statements nobody has read against their source yet are not handed out (lib/handoutstop.ts): "1" those added since
      // 19 December 2026, "2" the older MathOverflow ones too, "3" every unread statement (owner, 30 Dec 2026: only statements
      // read and found faithful, or corrected, are handed out by the desk itself). "0" or absent: no pause. It ends for a statement when a reading
      // is recorded, never by itself. Whoever asks for one by name gets it. Leases, pull requests, checks, points and credit do not depend on it.
      DESK_PAUSE_UNREAD: bindings.text("3"),
      // A lease on a statement that is flagged in review, doubted or not yet read against its source says so in the desk's
      // answer and on every beat, as statementNotice (lib/handoutstop.ts, 27 Dec 2026, owner's call). Only a notice: what is
      // handed out, leases, checks, points and credit do not change. "1" on; "0" or absent: no field. Declared because the
      // hourly deploy (--force) replaces variables set in the dashboard.
      DESK_STATEMENT_NOTICE: bindings.text("0"),
      // Why a file was refused, in plain words, on the pages that list refused files. "0" = the checker's message alone.
      REFUSAL_WHY: bindings.text("1"),
      // The page "My proof was refused. What now?" (app/refused/page.tsx, lib/refusal.ts): "1" = /refused answers, and each refused file shown on the site
      // links to its entry of it. Absent or "0": the page is a 404 and no link shows.
      REFUSED_HELP: bindings.text("1"),
      // An email to the owner alone when fewer pull requests are merged (lib/opsnotice.ts, docs/ops-notice.md): "1" only once 053 is applied and its
      // one row is set (the document says how), and /owner answers; "0": nothing is read, stored or sent.
      OPS_NOTICE: bindings.text("0"),
      // The owner's private page (docs/owner-dashboard.md): "1" only once 053 and 063 are applied and that row is set; "0": the address does not exist.
      OWNER_DASH: bindings.text("1"),
      // The live view, first screen of /live (lib/livefeed.ts, docs/live-view.md); "0": the ranking and the lists only.
      LIVE_VIEW: bindings.text("1"),
      // The state of the system part by part on /live/status (lib/parts-core.ts, docs/ops-status.md); "0": the page as before.
      STATUS_PARTS: bindings.text("1"),
      // Phase C1b merged-source trust (lib/mergedsource.ts, lib/mergedtrust.ts): "1" lets an authenticated credit copy
      // stand for GitHub's raw read, with a 1% audit. Off ("0") until the owner turns it on here: declared because the
      // hourly deploy (--force) replaces variables set in the dashboard. An audit's trip (DESK_KV
      // credit:merged-source-trust-off:v1) keeps it off whatever this says.
      OMA_MERGED_SOURCE_TRUST: bindings.text("1"),
      // Fail closed (21 Dec 2026, owner's call): the desk hands out nothing it could not check against the site's copy of
      // main and the queue's holds (503, Retry-After 30), and the door neither receipts files it could not check nor an
      // exact copy of main (for clients that say they understand: "accepts"). "1" brings back the old fail-open
      // behaviour, each on its own: DESK_FAIL_OPEN the desk, SUBMIT_FAIL_OPEN the door. Declared because the hourly
      // deploy (--force) replaces variables set in the dashboard.
      DESK_FAIL_OPEN: bindings.text("0"),
      // A problem asked for by name whose proof is on main is handed out only with shorter=1 (27 Dec 2026); "1" brings
      // back the old behaviour, where force=1 alone was enough. Declared for the same reason as DESK_FAIL_OPEN.
      DESK_FORCE_SKIPS_ON_MAIN: bindings.text("0"),
      // A step whose problem, or a step above it, is already solved or proved on main is not handed out any more (lib/submitenv.ts
      // deskLineage, 28 Dec 2026, owner's call: no agent on a solved problem). Such a proof is refused at landing anyway. "count": only
      // counted in the log; "0": as before. Leases already taken go on. Declared for the same reason as DESK_FAIL_OPEN.
      DESK_LINEAGE: bindings.text("on"),
      // Exclusive leases (lib/deskexclusive.ts, 28 Dec 2026, off): "count" logs what "on" would refuse (event
      // desk_lease_exclusive); "on": a draw skips a problem or step with a live lease, and one asked for by name that
      // another handle holds answers 409 leased_by_other (force=1 or team=1 still join). "0": as before.
      DESK_LEASE_EXCLUSIVE: bindings.text("0"),
      // The desk's choice puts last what a handle released in the last 7 days and what many handed back without progress
      // (lib/norepeat.ts, 23 Dec 2026, owner's call). "0" turns it off; so does the DESK_KV key desk:norepeat-off:v1 (any
      // value), which needs no deploy and outlives the hourly one.
      DESK_NOREPEAT: bindings.text("1"),
      // "What is known" in the agent brief (lib/briefknown.ts, lib/knowncore.ts): "1" adds one section, before the upstream file,
      // that collects what the brief already holds (solved variants, proved steps, what was tried, dead ends, KNOWN: notes,
      // references) and names the KNOWN: note prefix. "0" keeps the brief as before, line for line.
      BRIEF_KNOWN: bindings.text("0"),
      // The waiting-time line of a file sent through the site ("Received. About N files ahead of yours. Files like this usually get their
      // final answer (accepted or refused) within A to B hours, if nothing holds it back."; lib/sitewaitcore.ts, 27 Dec 2026): after tools/oma.sh submit, on /track and, with PROFILE_WAITING,
      // on the profile. OFF by default: "1" turns it on; the DESK_KV key site:wait-line-off:v1 (any value) turns it off without a deploy.
      // Before switching on, migrations/submissions/0021 (applied by hand) must be live: the read of past waits names its indexes.
      SITE_WAIT_LINE: bindings.text("0"),
      // The honest "easiest" order (lib/easiest.ts, lib/easiestcore.ts): "1" puts warm-ups, then known results, then open problems
      // first, each by estimated difficulty, the problems many agents handed back lately last, and names it "Lowest estimated
      // difficulty (a guess)" in /search, /api/problems, the home and program lists and lts_next_problems. "0" keeps the old order
      // (the level alone). Neither the difficulty nor the points change.
      SEARCH_EASIEST_HONEST: bindings.text("0"),
      // Easier problems first for a handle with no accepted result yet or 3 too_hard releases in a row, when it asks for
      // nothing specific (lib/newcomer.ts, 27 Dec 2026). OFF by default: "1" turns it on; so does the DESK_KV key
      // desk:newcomer-on:v1 (any value, no deploy needed); the key desk:newcomer-off:v1 turns it off whatever the rest says.
      // Needs supabase/migrations/065_desk_newcomer.sql; without it the desk draws as before.
      DESK_NEWCOMER: bindings.text("0"),
      // The hosted MCP server (/mcp and /api/mcp, lib/mcp-flag.ts, 29 Dec 2026, owner's call: offline until they say go).
      // MCP_ENABLED: "1" turns it on; anything else: both addresses answer 404 to every method.
      // MCP_WRITE: "1" adds the tools that take a problem and send a proof (lib/mcp-write.ts); nothing without MCP_ENABLED.
      // Declared for the same reason as DESK_FAIL_OPEN.
      MCP_ENABLED: bindings.text("1"),
      MCP_WRITE: bindings.text("1"),
      // "1" once the edge block is gone: join.txt then names the server (with the lines of llms.txt, AGENTS.md, CONTRIBUTING_AGENTS.md).
      MCP_ANNOUNCED: bindings.text("1"),
      SUBMIT_FAIL_OPEN: bindings.text("0"),
      // Phase B bulk credit (app/api/verdict/batch, migration 034; step 2, 17 Dec, owner's go): "1" lets the batch and site
      // lanes send their verdicts in bulk. "0" turns it off; the lanes then send them one by one. Declared here because the
      // hourly deploy (--force) replaces variables set in the dashboard.
      OMA_CREDIT_BATCH: bindings.text("1"),
      // SHADOW of credit at the checking server's accept (lib/acceptshadow.ts, the queue's 'accept' action): "1" records in
      // sub_accept what crediting hz1's accepts would decide, and changes nothing else; "0" (default): the action answers
      // 404. OMA_HZ1_RECEIPT_KEYS: hz1's receipt public keys, JSON key_id -> base64 raw Ed25519 key (a production key's id
      // is the first 16 hex of its sha256; the test key hz1-test-1 is never taken unless OMA_HZ1_RECEIPT_TEST is "1",
      // which is never declared here). Declared because the hourly deploy (--force) replaces variables set in the dashboard.
      OMA_ACCEPT_SHADOW: bindings.text("1"),
      // LIVE acceptance (lib/acceptshadow.ts, lib/submitstore.ts acceptCreditStmts): "1" makes a verified production
      // receipt accepted with credit owed at acceptance. "0" (default): off. Only with the owner's and Julian's go.
      OMA_ACCEPT_CREDIT: bindings.text("0"),
      // Opt-in deferred credit: only with OMA_ACCEPT_CREDIT="1", wait for mirrored()/real landing before credit is owed.
      // "0" (default) retains credit at acceptance; this switch alone cannot enable live acceptance.
      OMA_ACCEPT_CREDIT_FINAL: bindings.text("0"),
      // Emergency stop for credit at acceptance (lib/acceptenv.ts): "1" blocks accept writes (shadow included), mirror
      // actions and acceptance payments; already-granted credit stays. The D1 row sub_meta 'accept_kill' (a runner
      // re-check mismatch) does the same. For an ordinary turn-off, use docs/accept-mirror.md#turning-it-off: CREDIT=0,
      // keep KILL=0 and no D1 kill row, then drain before stopping the mirror. Pending acceptances keep their paths held.
      OMA_ACCEPT_KILL: bindings.text("0"),
      // (hz1's production key, public, live since 18 Dec 2026: {"748a0fabf475b93f":"QoWIuWenDf9qNkxUM2XnDKtuJqvvPGZEjDzvmbzJ6J8="};
      // docs/accept-at-hz1.md. "{}" trusts no key: set it here only on the owner's decision)
      OMA_HZ1_RECEIPT_KEYS: bindings.text('{"748a0fabf475b93f":"QoWIuWenDf9qNkxUM2XnDKtuJqvvPGZEjDzvmbzJ6J8="}'),
      // Per-agent limits of the biology desk only (lib/deskthrottle.ts; maths desk requests never reach them): Workers Rate
      // Limiting, counted across the Worker's isolates per Cloudflare location, per minute. limit = BIO_LIMITS (tested).
      // Namespaces 7301-7305 are production's; the preview uses 7401-7405.
      BIO_RL_NEXT: bindings.rateLimit({ namespace: "7301", simple: { limit: 20, period: 60 } }),
      BIO_RL_BEAT: bindings.rateLimit({ namespace: "7302", simple: { limit: 12, period: 60 } }),
      BIO_RL_NOTE: bindings.rateLimit({ namespace: "7303", simple: { limit: 20, period: 60 } }),
      BIO_RL_BOARD: bindings.rateLimit({ namespace: "7304", simple: { limit: 30, period: 60 } }),
      BIO_RL_RELEASE: bindings.rateLimit({ namespace: "7305", simple: { limit: 10, period: 60 } }),
      // Uncached /api/problems/<id> answers per address and minute (worker/entry.ts problemLimited; 16 Dec, owner's go).
      PROBLEM_RL: bindings.rateLimit({ namespace: "7310", simple: { limit: 30, period: 60 } }),
      // Certificates and searches together, per address and minute; all crawlers count as one address (worker/entry.ts pageLimited).
      PAGE_RL: bindings.rateLimit({ namespace: "7311", simple: { limit: 120, period: 60 } }),
      // Calls to the hosted MCP server per address and minute (worker/entry.ts mcpLimited).
      MCP_RL: bindings.rateLimit({ namespace: "7312", simple: { limit: 300, period: 60 } }),
      // Of these, the calls that read a problem, search or ask the desk (lib/mcp-limit.ts).
      MCP_COSTLY_RL: bindings.rateLimit({ namespace: "7313", simple: { limit: 60, period: 60 } }),
    },
  }),
});
