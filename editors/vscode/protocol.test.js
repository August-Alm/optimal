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
function query(method, id, uri, line, character) {
  send(`textDocument/${method}`, { textDocument: { uri }, position: { line, character } }, id);
}

function runServer() {
  const run = spawnSync(path.join(root, '_build/default/bin/lsp.exe'), [], {
    input: messages.splice(0).join(''), encoding: 'utf8', timeout: 10000
  });
  assert.equal(run.status, 0, run.stderr || String(run.error));
  return run.stdout.split(/Content-Length: \d+\r\n\r\n/).slice(1).map(JSON.parse);
}

const compiled = path.join(root, '_build/default/stdlib/compiled');
assert.ok(!fs.existsSync(path.join(compiled, 'io.opti')));
const client = pathToFileURL(path.join(compiled, 'client.opt')).href;
const io = pathToFileURL(path.join(compiled, 'io.opti')).href;
send('initialize', { rootUri: pathToFileURL(compiled).href }, 'init');
send('initialized', {});
open(client, 'import Stdlib\nopen Stdlib\ndef main: int = Io.open_file');
query('hover', 'compiled', client, 2, 22);
query('completion', 'complete', client, 2, 23);
open(io, 'val open_file: string -> mode -> t<handle>');
query('hover', 'removed', client, 2, 22);
change(io, 2, '(** Unfinished');
send('shutdown', {}, 2);
send('exit');
const standalone = runServer();
const lookup = id => standalone.find(reply => reply.id === id).result;
const docs = lookup('complete').items.find(item => item.label === 'open_file').documentation;
assert.equal(docs.kind, 'markdown');
assert.match(docs.value, /`mode`\.\n\nUse `with_file`/);
assert.equal(lookup('compiled').contents.value, lookup('removed').contents.value + '\n\n' + docs.value);
assert.ok(standalone.some(reply => reply.params?.uri === io && reply.params.diagnostics[0]?.code === 'E0100'));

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
change(uri + 'i', 2, '(** First **line**.\n\n    Second `line`. *)\nval answer: int');
query('hover', 'implementation', uri, 0, 6);
query('hover', 'signatureDoc', uri + 'i', 3, 5);
send('textDocument/didSave', { textDocument: { uri } });
send('textDocument/didClose', { textDocument: { uri: uri + 'i' } });
change(uri, 4, 'import Stdlib\nopen Stdlib\ndef main: int = List.ma');
query('completion', 'members', uri, 2, 23);
change(uri, 5, 'import String\ndef main: int = String.');
query('completion', 'dot', uri, 1, 23);
change(uri, 6, `def previous (private_arg: int): int = private_arg
def example (price: int): int =
  let product = 3
  pr
def premature: int = 1
def main: int = 0`);
query('completion', 'locals', uri, 3, 4);
const stringSource = path.join(stdlib, 'string.opti');
const documented = fs.readFileSync(stringSource, 'utf8').replace('val byte:', '// A single byte.\nval byte:');
change(pathToFileURL(stringSource).href, 2, documented);
const expression = 'def main: string = "\u{1d11e}" ++ String.byte 65';
change(uri, 7, `import Stdlib\nopen Stdlib\n${expression}`);
query('hover', 'importDoc', uri, 2, expression.indexOf('byte') + 2);
change(pathToFileURL(stringSource).href, 3, documented.replace('A single byte.', 'Edited.'));
query('hover', 'refresh', uri, 2, expression.indexOf('byte') + 2);
query('completion', 'unicode', uri, 2, expression.indexOf('byte') + 2);
query('completion', 'literal', uri, 2, expression.indexOf('"') + 1);
change(uri, 8, 'import String\nopen String\ndef main: int =\n  let byte: int = 42\n  byte');
query('hover', 'shadow', uri, 4, 4);
send('textDocument/didClose', { textDocument: { uri } });
send('shutdown', {}, 2);
send('exit');

const replies = runServer();
const init = replies.shift();
assert.equal(init.id, 'init');
assert.ok(init.result.capabilities.hoverProvider);
assert.ok(init.result.capabilities.completionProvider.triggerCharacters.includes('.'));
assert.equal(replies.pop().result, null);
const result = id => replies.find(reply => reply.id === id).result;
const labels = id => result(id).items.map(item => item.label).sort();
assert.deepEqual(labels('members'), ['map', 'map2', 'mapi']);
assert.ok(labels('dot').includes('length'));
assert.deepEqual(labels('locals'), ['previous', 'price', 'product']);
assert.deepEqual(labels('unicode'), ['byte']);
assert.deepEqual(labels('literal'), []);
assert.match(result('importDoc').contents.value, /val byte: int -> string[^]*A single byte\./);
assert.match(result('refresh').contents.value, /Edited\./);
assert.match(result('shadow').contents.value, /byte: int\n/);
assert.doesNotMatch(result('shadow').contents.value, /Edited/);
for (const id of ['implementation', 'signatureDoc']) {
  assert.match(result(id).contents.value, /answer: int/);
  assert.equal(result(id).contents.kind, 'markdown');
  assert.match(result(id).contents.value, /First \*\*line\*\*\.\n\nSecond `line`\./);
}
const reports = replies.filter(reply => reply.method === 'textDocument/publishDiagnostics').map(reply => reply.params);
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