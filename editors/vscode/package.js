const fs = require('node:fs');
const path = require('node:path');
const { execFileSync } = require('node:child_process');

const root = path.resolve(__dirname, '../..');
execFileSync('dune', ['build', 'bin/lsp.exe', '@stdlib'], { cwd: root, stdio: 'inherit' });
const build = path.join(root, '_build/default');
process.chdir(__dirname);
fs.rmSync('server/stdlib', { recursive: true, force: true });
fs.mkdirSync('server/stdlib', { recursive: true });
fs.copyFileSync(path.join(build, 'bin/lsp.exe'), 'server/optml-lsp');
fs.chmodSync('server/optml-lsp', 0o755);
const compiled = path.join(build, 'stdlib/compiled');
for (const file of fs.readdirSync(compiled)) {
  if (!file.endsWith('.olib')) continue;
  fs.copyFileSync(path.join(compiled, file), path.join('server/stdlib', file));
}
execFileSync('npx', ['--yes', '@vscode/vsce@3.6.2', 'package', '--target', `${process.platform}-${process.arch}`,
  '--allow-missing-repository', '--skip-license', '--out', 'optml.vsix'], { stdio: 'inherit' });