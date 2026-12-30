// What the tools of lib/mcp-more.ts read, for tests/mcp_stub.mjs: small made-up records (globalThis.__mcpDesk.more), and
// a switch that makes chosen reads fail (more.fail: names of functions; more.empty: they answer null). Everything else
// is the site's own code: refusals, steps, notes, track, find, one-step, livefeed's shape.
const F = (name, body) => `${name} = async (...a) => { const M = globalThis.__mcpDesk.more; if (M.slow) { M.slow.push("+${name}"); await new Promise((r) => setTimeout(r, 5)); M.slow.push("-${name}"); } if (M.fail.has("${name}") || M.fail.has("*")) throw new Error("${name} is down"); if (M.empty.has("${name}")) return null; return (${body})(M, ...a); }`;
const D = "const D = globalThis.__mcpDesk;";
const EXTRA = {
  "@/lib/flags": "export const NEUROLOGY_ENABLED = true, ONE_STEP_ENABLED = true;",
  "@/lib/db": `
    export const submitEventsFresh = () => !D.more.staleEvents, priorSubmissions = async () => D.more.older();
    export const ${F("getProfileCopy", "(M, h) => { const p = M.profiles[h.toLowerCase()]; return { value: p ?? null, ok: true, at: M.at, asked: true }; }")};
    export const ${F("getLeaderboardKeptRead", "(M) => ({ value: M.board, ok: true })")}, ${F("getWindowBoard", "(M, m) => M.windows[m] ?? []")}, boardMadeAt = () => D.more.at;
    export const ${F("getSolvedKeptWhere", "(M, keep) => rows().filter((r) => keep(r.problem_id, r.handle))")}, ${F("getStepsWhere", "async (M, keep) => (await getSteps()).filter((s) => keep(s.id))")};
    export const ${F("isActive", "(M, id) => D.events.some((e) => e.problem_id === id)")}, ${F("getEventsOrNull", "(M, n, id, kind) => kind === 'submit' ? M.eventPage ?? [] : D.events.filter((e) => e.problem_id === id).slice(-n).reverse()")}, returnsKept = async () => null;
    export const ${F("getContributionsOrNull", "(M, id) => M.shares[id] ?? []")}, ${F("elsewhereRead", "(M) => ({ reports: M.reports, read: !M.reportsUnread })")}, ${F("getCalendar", "(M) => M.days")};`,
  "@/lib/submissions": `
    export const openStates = (list, by, pr) => new Map(list.prs.filter((p) => p.pr === pr).map((p) => [pr, { ...p, state: p.st, url: "https://github.com/x/y/pull/" + pr }]));`,
  "@/lib/sitewait": "export const siteWaits = async () => new Map();",
};
const NEW = {
  "@/lib/waiting": `export const ${F("siteWaiting", "(M) => M.waiting")};`,
  "@/lib/withdrawn": "export const withdrawnFrom = (id) => (globalThis.__mcpDesk.more.gone.includes(id) ? { id, why: 'EXAMPLE ONLY', list: 'cs' } : null);",
  "@/lib/waitingcore": "export const waitingOn = () => true;",
  "@/lib/opsstatus": `export const ${F("opsView", "(M) => M.ops")};`,
  "@/lib/otherprs": "export const getOthers = async () => ({ at: new Date().toISOString(), others: [{ pr: 777, title: 'Physics result: phys-1', by: 'alice', since: '2026-12-29T00:00:00Z', kind: 'physics' }] });",
  "@/lib/ledger": `export const ${F("creditForPr", "(M, pr) => M.merged[pr] ?? null")};`,
  "@/lib/onestep": `export const ${F("oneStepNow", "(M) => M.oneStep")};`,
  "@/lib/explain": `export const ${F("proofText", "(M, id) => M.words[id] ?? null")};`,
  "@/lib/compare": `export const ${F("getPerson", "(M, h) => M.people[h.toLowerCase()] ?? null")};`,
  "@/lib/livefeed": `export const ${F("liveFeed", "(M) => M.feed")};`,
  "@/lib/find": `import { PROBLEMS, FIELDS, SOURCES, toCard } from "@/lib/catalog"; ${D}
    export const ${F("answer", "(M, f) => { const all = PROBLEMS.filter((p) => (f.state === 'known' ? p.kind === 'known' : p.kind === 'open') && (!f.field || p.fields.includes(f.field)) && (!f.source || p.source === f.source)); M.asked = f; return { total: all.length, items: all.slice((f.page - 1) * 30, f.page * 30).map((p) => ({ ...toCard(p), liveAgents: D.live()[p.id] ?? 0 })), unsure: false, proofsUnread: D.marksUnread, asOf: M.asOf ? { time: new Date(M.asOf).toISOString().slice(11, 16) } : null }; }")};
    export const ${F("optionsOf", "() => ({ fields: FIELDS.map((x) => [x, 40]), sources: SOURCES.map((x) => [x, 5]), levels: [['easier', 10], ['medium', 10], ['hard', 10], ['veryhard', 10]], years: [], noYear: 0, total: 40 })")};`,
  "@/lib/neurology": "export const neuroProblems = () => [{ id: 'neuro-1', title: 'EXAMPLE ONLY neurons', check: 'lean', difficulty: 'hard' }], neuroExtras = () => ({ listed: true }), neuroStatus = () => 'open', neuroProblem = () => null;",
  "@/app/p/[id]/agent.txt/route": `export const ${F("GET", "async (M, req, ctx) => { const id = decodeURIComponent((await ctx.params).id); return id in M.briefs ? new Response(M.briefs[id]) : new Response('No problem', { status: id === 'gone-1' ? 410 : 404 }); }")};`,
  "@/content/notes_hidden.json": "export default { ids: [9001] };",
};
export const more = {
  fail: new Set(), empty: new Set(), at: Date.parse("2026-12-30T08:00:00Z"), profiles: {}, board: [], windows: {}, shares: {}, reports: {}, days: [{ day: "2026-12-30", claims: 5, released: 1, submitted: 3, solved: 2, reduced: 1, people: 4 }, { day: "2026-12-29", claims: 9, released: 2, submitted: 6, solved: 4, reduced: 0, people: 7 }], waiting: [2, 0, 0], ops: { sample: null, hours: [] },
  slow: null, pending: {}, listed: true, gone: [], prs: [], queue: { running: 4, queued: 40, perHour: 80 }, merged: {}, oneStep: [], words: {}, people: {}, feed: { at: Date.now(), items: [{ k: "e0", t: Date.parse("2026-12-30T07:00:00Z"), kind: "back", title: "EXAMPLE ONLY", href: "/p/mo-1", by: "dan" }], refusals: true }, briefs: {},
};
export const clearDesk = () => ({
  mainSnapshot: async () => ({ files: new Map(), splits: new Set(), observedAt: new Date().toISOString() }),
  deskFinalHolds: async () => ({ holds: new Map(), truncated: false }),
  receiptSeqAtOrAfter: async () => 1,
  deskWindowHolds: async () => new Map(),
});
/** Adds these to the stubs of tests/mcp_stub.mjs, once its desk exists. */
export function extend(stubs) {
  globalThis.__mcpDesk.more = more;
  stubs["@/lib/pendingprs"] += "\nexport const pendingComplete = () => pendingListed() && !globalThis.__mcpDesk.more.partial;";
  stubs["@/lib/pendingprs"] = stubs["@/lib/pendingprs"].replace("pendingCapped = () => new Set()", "pendingCapped = () => new Set(globalThis.__mcpDesk.more.capped)");
  stubs["@/lib/submitenv"] = stubs["@/lib/submitenv"].replace('siteHoldLong = () => "off"', 'siteHoldLong = () => E.long ?? "off"');
  for (const [k, v] of Object.entries(EXTRA)) stubs[k] += `\n${v}`;
  Object.assign(stubs, NEW);
  // (the list of open pull requests with its queue, as the merger publishes it)
  stubs["@/lib/submissions"] = stubs["@/lib/submissions"].replace("prs: [] }", "prs: D.more.prs, queue: D.more.queue }");
  // (open pull requests that hold a problem: more.pending, id -> row of lib/taken-core.ts)
  stubs["@/lib/pendingprs"] = stubs["@/lib/pendingprs"].replace("getPending = async () => new Map()", "getPending = async () => new Map(Object.entries(globalThis.__mcpDesk.more.pending))");
  // (two reads that the stub has already: here they can fail too, and a step has points)
  const swap = (a, b) => { if (!stubs["@/lib/db"].includes(a)) throw new Error(`tests/mcp_stub.mjs has no ${a}`); stubs["@/lib/db"] = stubs["@/lib/db"].replace(a, b); };
  swap("statsAsOf = () => null, solvedAsOf = () => null", "statsAsOf = () => D.more.asOf ?? null, solvedAsOf = statsAsOf");
  swap("getStepTree = async (id) => ({ steps: steps(id) })", F("getStepTree", "(M, id) => ({ steps: steps(id).map((s) => ({ points: 5, ...s })), statements: true })"));
  swap("getSolvedNearKept = async () => ({ rows: rows(), at: null, unread: false })", F("getSolvedNearKept", "(M) => ({ rows: rows(), at: M.asOf ?? null, unread: D.marksUnread })"));
}
