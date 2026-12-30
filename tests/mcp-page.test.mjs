// /connect, the page of the hosted MCP server (app/connect, lib/mcp-page.ts): its lists name every tool and prompt of the
// server and no other, its texts to copy are what the server takes, and it is hidden until the server is announced.
// Run: node --experimental-strip-types --no-warnings --test tests/mcp-page.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { rpc, switches } from "./mcp_stub.mjs";

const read = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");
const { TOOLS, PROMPTS, SAY, MCP_URL, CLAUDE_CODE, CODEX, CURSOR, GEMINI, QUOTA_COMMAND, QUOTA_SENTENCE } = await import("../lib/mcp-page.ts");
const { getPrompt } = await import("../lib/mcp-guide.ts");
const names = (list) => list.map((x) => x.name).sort();
const listed = async (what) => names((await rpc(`${what}/list`)).result[what]);

test("the page names every tool of the server, and no other, with the write tools on and off", async () => {
  switches("1", "1");
  assert.deepEqual(names(TOOLS), await listed("tools"), "lib/mcp-page.ts TOOLS: one line for each tool of the server");
  switches("1", "0");
  assert.deepEqual(names(TOOLS.filter((t) => !t.write)), await listed("tools"), "write: true on the tools that MCP_WRITE adds, and only on them");
});

test("the page names every ready-made prompt, and no other", async () => {
  switches("1", "1");
  assert.deepEqual(names(PROMPTS), await listed("prompts"), "lib/mcp-page.ts PROMPTS: one line for each prompt");
});

test("one short line for each, said once", () => {
  const all = [...TOOLS, ...PROMPTS];
  assert.equal(new Set(all.map((x) => x.does)).size, all.length);
  for (const x of all) assert.ok(x.does.endsWith(".") && x.does.length >= 20 && x.does.length <= 110, `${x.name}: ${x.does.length}`);
  const asks = SAY.flatMap((x) => x.say.map((s) => s.ask));
  assert.equal(new Set(asks).size, asks.length);
  for (const x of SAY) assert.ok(x.say.some((s) => x.write || !s.write), `${x.want}: a row that shows with MCP_WRITE off needs a sentence that works then`);
});

test("what is left of a quota comes first, with what the server cannot do", () => {
  assert.equal(SAY[0].want, "Use what is left of my quota");
  assert.deepEqual(PROMPTS.slice(0, 2).map((p) => p.name), ["use_remaining_quota", "work_until_reset"]);
  const page = read("app/connect/page.tsx"), limit = page.indexOf("The server cannot see your quota.");
  assert.ok(page.indexOf('id="say"') < limit && limit < page.indexOf("SAY.filter"), "the limit is said above the examples");
});

test("the neurology tool is named only where its section is on", () => {
  assert.match(read("lib/mcp-page.ts"), /\.\.\.\(NEUROLOGY_ENABLED \? \[\{ name: "lts_list_neurology", [^\n]*\}\] : \[\]\),\n/);
});

test("the commands of the quota recipe are ones the server takes, and mean what the page says", () => {
  switches("1", "1");
  const run = (line, name, order) => {
    const [command, ...rest] = line.split(" ");
    assert.equal(command, `/mcp__left-to-solve__${name}`);
    assert.ok(rest.includes("YOUR_GITHUB_NAME"));
    const args = Object.fromEntries(rest.map((v, i) => [order[i], v === "YOUR_GITHUB_NAME" ? "your-name" : v]));
    assert.equal(args.handle, "your-name");
    const p = getPrompt(name, args);
    assert.equal(p.error, undefined);
    return p.messages[0].content.text;
  };
  assert.match(run(QUOTA_COMMAND.count, "use_remaining_quota", ["handle", "max_problems", "stop_at", "area"]), /Stop after 3 problems/);
  const time = run(QUOTA_COMMAND.time, "work_until_reset", ["stop_at", "handle", "area"]);
  assert.match(time, /Stop at 18:30, my local time/);
  assert.doesNotMatch(time, /Stop after \d+ problems/);
  assert.match(QUOTA_SENTENCE.count, /at most 3 problems/);
  assert.match(QUOTA_SENTENCE.time, /until 18:30 today/);
});

test("the order of the prompt's arguments is the one the page writes them in", async () => {
  switches("1", "1");
  const { prompts } = (await rpc("prompts/list")).result, args = (name) => prompts.find((p) => p.name === name).arguments.map((a) => a.name);
  assert.deepEqual(args("use_remaining_quota").slice(0, 3), ["handle", "max_problems", "stop_at"]);
  assert.deepEqual(args("work_until_reset").slice(0, 2), ["stop_at", "handle"]);
});

test("every set-up gives the server's own address, and no header", () => {
  assert.equal(MCP_URL, "https://lefttosolve.com/mcp");
  for (const s of [CLAUDE_CODE, CODEX, CURSOR, GEMINI]) {
    assert.ok(s.includes(MCP_URL), s);
    assert.ok(s.includes("left-to-solve"), s);
    assert.doesNotMatch(s, /header|token|key/i);
  }
  assert.equal(JSON.parse(CURSOR).mcpServers["left-to-solve"].url, MCP_URL);
  assert.doesNotMatch(read("app/connect/page.tsx") + read("lib/mcp-page.ts"), /--header|http_headers/);
});

test("hidden until the server is announced: a 404, no link, nothing in the sitemap or join.txt", async () => {
  const page = read("app/connect/page.tsx");
  assert.match(page, /export default function Connect\(\) \{\n {2}if \(!mcpAnnounced\(\)\) notFound\(\);/);
  assert.match(page, /return !mcpAnnounced\(\) \? \{\} : \{/);
  assert.match(page, /export const dynamic = "force-dynamic";/, "never stored: a stored page would outlive the switch");
  // each link stands behind the switch, on its own line
  for (const f of ["app/layout.tsx", "app/join/page.tsx"]) {
    const lines = read(f).split("\n").filter((l) => l.includes('"/connect"'));
    assert.equal(lines.length, 1, f);
    assert.match(lines[0], /mcpAnnounced\(\) && /, f);
  }
  assert.match(read("lib/sitemaps.ts"), /\.\.\.\(mcpAnnounced\(\) \? \[daily\("connect", [\d.]+\)\] : \[\]\)/);
  assert.match(read("app/privacy/page.tsx"), /\{mcpAnnounced\(\) && <>\n *<h2 id="mcp">/);
  assert.doesNotMatch(read("components/Nav.tsx"), /"\/connect"/);
  // (llms.txt is a plain file: its line comes and goes with the switch, in the same change)
  (/MCP_ANNOUNCED: bindings\.text\("1"\)/.test(read("cloudflare.config.ts")) ? assert.match : assert.doesNotMatch)(read("public/llms.txt"), /\/connect\b/);
  const { joinText } = await import("../lib/join.ts");
  for (const [on, write, announced, want] of [["0", "0", "0", false], ["1", "1", "0", false], ["0", "0", "1", false], ["1", "0", "1", true], ["1", "1", "1", true]]) {
    switches(on, write, announced);
    assert.equal(joinText().includes("lefttosolve.com/connect"), want, `${on}${write}${announced}`);
  }
  switches("1", "1", "0");
});
