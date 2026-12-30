// The four MCP reads over the real deskWindowHolds query. The HTTP route and all data stay in this process.
import test, { afterEach, beforeEach } from "node:test";
import assert from "node:assert/strict";
import { DatabaseSync } from "node:sqlite";
import { desk, door, switches, tool } from "./mcp_stub.mjs";
import { clearDesk, more } from "./mcp_more_stub.mjs";

const { D1SubmitStore } = await import("../lib/submitstore.ts");
const { eligibility } = await import("../lib/mcp-eligibility.ts");
const { forgetDeskHolds, setLongHoldForTests } = await import("../lib/deskholds.ts");
const { EV } = await import("../lib/event.ts");
const { TWINS } = await import("../lib/taken-core.ts");
const id = "oeis-a000000", proof = (x) => `proofs/${x}.lean`, hour = 3600_000;
const now = Date.parse("2026-12-30T18:25:54Z"), ago = (ms) => new Date(now - ms).toISOString();
let db, queries, paths, finals, ip = 0;
const add = (seq, path, age, handle = "Sender", state = "queued") => {
  db.prepare("INSERT INTO sub_receipts VALUES (?, ?, ?, ?)").run(seq, path, handle, ago(age));
  db.prepare("INSERT INTO sub_queue VALUES (?, ?)").run(seq, state);
};
const call = async (name, args) => {
  const r = await tool("lts_" + name, args, { ip: `198.51.100.${++ip}` });
  assert.equal(r.isError, false, JSON.stringify(r.data));
  return r.data;
};
function unknown(result, code) {
  assert.equal(result.takeable, null);
  assert.equal(result.takeableUnknown?.code, code);
  assert.ok(result.takeableUnknown.note.length < 150);
  assert.doesNotMatch(JSON.stringify(result.takeableUnknown), /Sender|reader|https?:|@|\/r\/|oeis-|erdos-/);
}
const check = async (x, handle) => (await call("check_problems", { ids: [x, x], handle })).problems[0];
beforeEach((t) => {
  switches("1", "0");
  t.mock.timers.enable({ apis: ["Date"], now });
  forgetDeskHolds();
  desk.crowd = { "erdos-1": 1 };
  more.asOf = null; more.partial = desk.marksUnread = false; more.pending = {}; more.capped = []; door.long = "off";
  queries = finals = 0; paths = [];
  db = new DatabaseSync(":memory:");
  db.exec("CREATE TABLE sub_receipts(seq INTEGER PRIMARY KEY, path TEXT, handle TEXT, received_at TEXT); CREATE INDEX sub_receipts_path ON sub_receipts(path,seq); CREATE TABLE sub_queue(seq INTEGER PRIMARY KEY, state TEXT)");
  const store = new D1SubmitStore({ prepare: (sql) => ({ bind: (...args) => ({ all: async () => {
    queries++;
    return { results: db.prepare(sql).all(...args) };
  } }) }) });
  store.init = async () => {};
  door.store = { ...clearDesk(), deskFinalHolds: async () => { finals++; return { holds: new Map() }; },
    deskWindowHolds: (ps, ...args) => { paths.push(ps); return store.deskWindowHolds(ps, ...args); } };
});
afterEach(() => db.close());

test("a fixed queue blocks all four reads, cold and warm, without revealing the sender or changing pendingPRs", async () => {
  add(1, proof(id), 5 * hour, "Sender", "claimed");
  add(2, proof(id), hour, "Second");
  add(3, proof(id), hour / 2, "Third");
  for (const waiting of [true, true, false]) {
    if (!waiting) db.exec("UPDATE sub_queue SET state = 'rejected'");
    const got = await call("get_problem", { id });
    const next = await call("next_problems", { limit: 5 });
    const batch = await call("check_problems", { ids: [id, id, "wiki-1"] });
    const pick = await call("pick_for_budget", { limit: 4 });
    assert.equal(got.takeable, !waiting);
    assert.deepEqual(got.pendingPRs, []);
    assert.equal(next.items.some((p) => p.id === id), !waiting);
    assert.equal(pick.problems.some((p) => p.id === id), !waiting);
    assert.deepEqual(batch.problems.map((p) => p.state), [waiting ? "a proof is waiting" : "free", "free"]);
    for (const d of [got, next, batch, pick]) {
      assert.equal(d.eligibilityCheckedAt ?? d.eligibility_checked_at, ago(0));
      assert.match(d.takeableMeans ?? d.takeable_means ?? d.note, /proof queue/);
      assert.doesNotMatch(JSON.stringify(d), /Sender|Second|Third|\/r\/1\b/);
    }
  }
  assert.equal(finals, 1);
  assert.equal(queries, 12);
  for (const ps of paths) assert.ok(ps.length <= 60 && ps.length === new Set(ps).size);
});

test("incomplete coverage cannot recommend a free problem, even with a warm final set", async () => {
  more.asOf = now - 6 * 60_000;
  assert.equal((await check(id)).state, "free");
  door.store.deskWindowHolds = async () => { throw Error("unreadable"); };
  const got = await call("get_problem", { id }), next = await call("next_problems", { source: "OEIS" });
  const batch = await call("check_problems", { ids: [id] }), pick = await call("pick_for_budget", {});
  for (const d of [got, next, batch, pick]) assert.ok(d.could_not_read.includes("files waiting at the site"));
  unknown(got, "queue_incomplete");
  assert.match(batch.problems[0].state, /not everything/);
  assert.ok([...next.items, ...pick.problems].every((p) => p.takeable === null));
  assert.equal(pick.next_step, undefined);
  for (const failure of [{ mainSnapshot: async () => null }, { deskFinalHolds: async () => ({ holds: new Map(), truncated: true }) }, { receiptSeqAtOrAfter: async () => { throw Error(); } }]) {
    forgetDeskHolds(); door.store = { ...clearDesk(), ...failure };
    assert.match((await check(id)).state, /not everything/);
  }
  door.store = { ...clearDesk(), mainSnapshot: async () => ({ files: new Map() }) };
  const missing = await call("get_problem", { id });
  assert.deepEqual(missing.could_not_read, ["reductions on main"]);
  unknown(missing, "split_index_unavailable");
  door.store = clearDesk(); more.partial = true;
  assert.match((await check(id)).state, /not everything/);
  door.store = null; more.partial = false;
  assert.equal((await call("get_problem", { id })).takeable, null);
});

test("exact paths, inclusive 24 hours, case-folded owner, cap and statement warning in one batch", async (t) => {
  const corrected = "oeis-a000028-c2";
  add(1, proof("oeis-a000028"), hour);
  assert.equal((await check(corrected)).state, "free");
  add(2, proof(corrected), 24 * hour, "Sender", "claimed");
  assert.equal((await check(corrected)).check_passed, false);
  assert.equal((await check(corrected, "reader")).by, "Sender");
  more.capped = ["sender"];
  assert.equal((await check(corrected)).state, "free");
  assert.match((await check(corrected, "sENder")).state, /your own/);
  more.capped = [];
  t.mock.timers.tick(1);
  assert.equal((await check(corrected)).state, "free");
  add(3, "statements/wiki-1.lean", 10 * 24 * hour);
  const n = queries;
  assert.match((await check("wiki-1", "sender")).receipt, /\/r\/3$/);
  assert.equal(queries, n + 1);
  assert.deepEqual(paths.at(-1), [proof("wiki-1"), "statements/wiki-1.lean"]);
});

test("long holds keep distinct 30-day, 7-day and 24-hour rows, applying the cut to the middle one only", async () => {
  door.long = "on";
  add(1, proof(id), 12 * 24 * hour);
  add(2, proof(id), 36 * hour);
  assert.match((await check(id)).state, /not everything/);
  setLongHoldForTests("on", new Map());
  assert.equal((await check(id, "reader")).state, "a proof is waiting");
  setLongHoldForTests("on", new Map([["sender", 1]]));
  assert.equal((await check(id, "reader")).state, "free");
  add(3, proof(id), hour);
  assert.equal((await check(id, "reader")).state, "a proof is waiting");
});

test("a final on either listing wins over an ordinary receipt, event exemption, owner and cap", async () => {
  const [a, b] = TWINS[0], saved = { ...EV };
  const read = async () => (await eligibility([a], "reader", [])).taken[a];
  try {
    add(1, proof(b), hour);
    assert.equal((await read()).passed, false);
    Object.assign(EV, { problems: [a], start: ago(hour), end: ago(-hour) });
    assert.equal(await read(), undefined);
    add(2, proof(a), hour);
    more.capped = ["reader"];
    for (const kind of ["checked", "accepted"]) {
      forgetDeskHolds();
      door.store.deskFinalHolds = async () => ({ holds: new Map([[proof(b), { [kind]: true, seq: 3, handle: "Reader", receivedAt: ago(40 * 24 * hour) }]]) });
      assert.equal((await read()).passed, true);
    }
  } finally { Object.assign(EV, saved); }
});

test("own PR still blocks, limit one uses a spare card and missing proofs are unknown", async () => {
  const row = { id, by: "Sender", pr: 123, src: "pr", since: ago(hour) };
  more.pending[id] = { ...row, rows: [row] };
  assert.equal((await check(id, "sEndEr")).state, "a proof is waiting");
  assert.ok(!(await call("pick_for_budget", { handle: "sender" })).problems.some((p) => p.id === id));
  more.pending = {};
  add(1, proof(id), hour);
  const { items } = await call("next_problems", { source: "OEIS", limit: 1 });
  assert.equal(items.length, 1);
  assert.notEqual(items[0].id, id);
  desk.marksUnread = true;
  assert.equal((await call("pick_for_budget", {})).problems[0].takeable, null);
  unknown(await call("get_problem", { id: items[0].id }), "proofs_unavailable");
  assert.equal((await call("get_problem", { id })).takeable, false);   // the receipt still rules it out
});

test("detail explains missing reports and pending data without overriding a hold", async () => {
  more.reportsUnread = true;
  try {
    for (const x of [id, "erdos-2.R1.H2"]) {
      const row = await call("get_problem", { id: x });
      unknown(row, "reports_unavailable");
      assert.equal(row.could_not_read, undefined);
    }
    add(1, proof(id), hour);
    const held = await call("get_problem", { id });
    assert.equal(held.takeable, false);
    assert.ok(!("takeableUnknown" in held));
    assert.match(held.reason, /waiting/);
  } finally { more.reportsUnread = false; }
  more.partial = true;
  unknown(await call("get_problem", { id: "oeis-a000001" }), "pending_incomplete");
});

test("more than one budget page still uses one window query, including the owner's files", async () => {
  desk.crowd = Object.fromEntries(desk.problems.slice(0, 25).map((x) => [x, 1]));
  const picks = await call("pick_for_budget", { handle: "reader", limit: 20 });
  assert.ok(more.asked.page > 1 && picks.problems.length > 0);
  assert.equal(queries, 1);
  assert.ok(paths[0].length <= 90);
});

test("pending coverage requires the lists and all event pages, while positive evidence survives failures", async (t) => {
  const { getPending, pendingComplete } = await import("../lib/pendingprs.ts");
  const { env } = await import("cloudflare:workers");
  const root = { items: [{ id, pr: 12, by: "Sender", since: ago(hour) }], at: ago(0), batchesAt: ago(0) };
  const page = Array.from({ length: 200 }, (_, i) => ({ id: 201 - i, problem_id: id, handle: "Sender", created_at: ago(hour) }));
  env.DESK_KV = { get: async () => root };
  const checkCoverage = async (want) => {
    t.mock.timers.tick(301_000);
    const map = await getPending();
    assert.ok(map.has(id));
    assert.equal(pendingComplete(map), want);
  };
  try {
    await checkCoverage(true);
    more.staleEvents = true;
    await checkCoverage(false);
    more.staleEvents = false;
    more.eventPage = [{ ...page[0], created_at: "invalid" }];
    await checkCoverage(false);
    more.eventPage = page;
    more.older = async () => { throw Error("offline"); };
    await checkCoverage(false);
    more.older = async () => page;
    await checkCoverage(false);
    more.older = async () => [];
    await checkCoverage(true);
    root.batchesAt = ago(3 * hour);
    await checkCoverage(false);
  } finally { delete env.DESK_KV; delete more.eventPage; delete more.older; }
});

// The same two main-index statements and one batch as a normal shortlist. Use the store's real age and range checks.
test("dated proofs still allow unsplit problems, but a reduction can close without a proof of its target", async () => {
  db.exec("CREATE TABLE main_sync(k PRIMARY KEY, commit_sha, synced_at, observed_at, gen, pending, load_gen); CREATE TABLE main_files(path TEXT PRIMARY KEY, blob, norm_len, added_at, load_gen)");
  db.prepare("INSERT INTO main_sync VALUES (1,'main',?,?,1,NULL,1)").run(ago(0), ago(0));
  const file = (path) => db.prepare("INSERT INTO main_files VALUES (?, 'blob', 1, ?, 1)").run(path, ago(0));
  const held = "oeis-a000001", settled = "oeis-a000002", split = "oeis-a000003", step = "erdos-2.R1.H2";
  add(1, proof(held), 60_000);
  file(proof(settled));
  file(`reductions/${split}.R27.lean`);
  file(proof(split + ".R27.H1")); file(proof(split + ".R27.H2"));
  let batches = 0, statements = 0;
  const store = new D1SubmitStore({
    prepare: (sql) => ({ sql, bind: (...args) => ({ sql, args }) }),
    batch: async (list) => {
      batches++; statements += list.length;
      return list.map(({ sql, args = [] }) => ({ results: db.prepare(sql).all(...args) }));
    },
  });
  store.init = async () => {};
  door.store.mainSnapshot = store.mainSnapshot.bind(store);
  more.oneStep = [{ problem: "erdos-2", step, proved: [{ k: 1 }] }];
  assert.ok(JSON.stringify((await call("what_now", {})).plan).includes(step));
  assert.equal((await call("get_problem", { id: split })).takeable, true);
  for (const age of [6 * 60_000, 3 * hour]) {
    more.asOf = now - age;
    const before = [batches, statements, queries];
    const got = await call("get_problem", { id });
    const batch = await call("check_problems", { ids: [id, held, settled, split, step] });
    const next = await call("next_problems", { source: "OEIS", limit: 6 });
    const pick = await call("pick_for_budget", { limit: 6 });
    assert.equal(got.takeable, true);
    assert.ok(!("takeableUnknown" in got));
    for (const result of [got, next, batch, pick]) assert.equal(result.could_not_read, undefined);
    for (const result of [got, next]) assert.match(result.asOfNote, /desk checks again/);
    assert.deepEqual([got.asOf, next.asOf, batch.accepted_proofs_as_of, pick.accepted_proofs_as_of], [ago(age), ago(age), ago(age), ago(age).slice(11, 16)]);
    assert.deepEqual([batches - before[0], statements - before[1], queries - before[2]], [4, 8, 4]);
    const [free, waiting, proved, reduced, child] = batch.problems;
    assert.equal(free.state, "free");
    assert.equal(waiting.state, "a proof is waiting");
    assert.match(proved.state, /on main/);
    for (const x of [reduced, child]) assert.match(x.state, /not everything/);
    for (const rows of [next.items, pick.problems]) {
      assert.equal(rows.find((x) => x.id === id)?.takeable, true);
      assert.ok(!rows.some((x) => x.id === held || x.id === settled));
      assert.equal(rows.find((x) => x.id === split)?.takeable, null);
    }
    for (const x of [held, settled]) assert.equal((await call("get_problem", { id: x })).takeable, false);
    unknown(await call("get_problem", { id: split }), "split_late");
    unknown(await call("get_problem", { id: step }), "step_late");
    // Steps already visible in the tree or registered list can precede their reduction on the index.
    const tree = await call("get_problem", { id: "erdos-2", include_steps: true });
    assert.ok(tree.stepsTotal > 0);
    unknown(tree, "split_late");
    assert.match((await call("check_problems", { ids: ["erdos-2", step] })).problems[0].state, /not everything/);
    const plan = JSON.stringify((await call("what_now", {})).plan);
    assert.ok(plan.includes(id) && ![held, settled, split, step].some((x) => plan.includes(x)));
  }
  more.oneStep = [];
  const [a, b] = TWINS[0];
  file(`reductions/${b}.R9.lean`);
  assert.ok((await eligibility([a], undefined, [], [], true)).paused.has(a));
  db.prepare("UPDATE main_sync SET observed_at = ?").run(ago(hour + 1));
  unknown(await call("get_problem", { id }), "main_unavailable");
  assert.match((await check(id)).state, /not everything/);
  assert.equal((await call("next_problems", {})).items[0].takeable, null);
  assert.equal((await call("pick_for_budget", {})).problems[0].takeable, null);
});
