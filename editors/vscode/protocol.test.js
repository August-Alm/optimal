const assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');
const fs = require('node:fs');
const path = require('node:path');
const { pathToFileURL } = require('node:url');

const root = path.resolve(__dirname, '../..');
const messages = [];
function send(method, params, id) {
  const body = JSON.stringify({ jsonrpc: '2.0', method, params, id });
  messages.push(`Content-Length: ${Buffer.byteLength(body)}\r\n\r\n${body}`);
}
function open(uri, text) {
  send('textDocument/didOpen', { textDocument: { uri, text, version: 1 } });
}
function change(uri, version, text) {
  send('textDocument/didChange', { textDocument: { uri, version }, contentChanges: [{ text }] });
}

send('initialize', { rootUri: pathToFileURL(root).href }, 'init');
send('initialized', {});
const stdlib = path.join(root, 'stdlib');
const sources = fs.readdirSync(stdlib).filter(file => /\.opti?$/.test(file));
for (const file of sources) {
  const source = path.join(stdlib, file);
  open(pathToFileURL(source).href, fs.readFileSync(source, 'utf8'));
}
const uri = pathToFileURL(path.join(root, '_build', 'editor test', 'sample.opt')).href;
open(uri, 'def main: int =');
change(uri, 2, `def feed<'a> : 'a -> ('a -> int) -> int =
  fun (x : 'a) =>
    let apply : ('a -> int) -> int = fun (f : 'a -> int) => f x
    if true then apply else apply
def main: int = 0`);
change(uri, 3, 'def answer: int = 42');
open(uri + 'i', 'val answer: bool');
change(uri + 'i', 2, 'val answer: int');
send('textDocument/didSave', { textDocument: { uri } });
send('textDocument/didClose', { textDocument: { uri: uri + 'i' } });
send('textDocument/didClose', { textDocument: { uri } });
send('shutdown', {}, 2);
send('exit');

const run = spawnSync(path.join(root, '_build/default/bin/lsp.exe'), [], {
  input: messages.join(''), encoding: 'utf8', timeout: 10000
});
assert.equal(run.status, 0, run.stderr || String(run.error));
const replies = run.stdout.split(/Content-Length: \d+\r\n\r\n/).slice(1).map(JSON.parse);
assert.equal(replies.shift().id, 'init');
assert.equal(replies.pop().result, null);
const reports = replies.map(reply => reply.params);
for (const file of sources) {
  const matching = reports.filter(report => report.uri === pathToFileURL(path.join(stdlib, file)).href);
  assert.ok(matching.length, file);
  for (const report of matching) assert.deepEqual(report.diagnostics, [], file);
}
const program = reports.filter(report => report.uri === uri);
assert.equal(program[0].diagnostics[0].code, 'E0110');
assert.equal(program[1].diagnostics[0].code, 'E0401');
assert.deepEqual(program.at(-1).diagnostics, []);
const signature = reports.filter(report => report.uri === uri + 'i');
assert.equal(signature[0].diagnostics[0].code, 'E0302');
assert.equal(signature[0].diagnostics[0].relatedInformation[0].location.uri, uri);
assert.equal(signature[1].version, 2);
assert.deepEqual(signature[1].diagnostics, []);