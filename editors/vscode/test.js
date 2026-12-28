const assert = require('node:assert/strict');
const fs = require('node:fs/promises');
const os = require('node:os');
const path = require('node:path');
const vscode = require('vscode');

function diagnostics(uri, code) {
  return new Promise((resolve, reject) => {
    const timer = setTimeout(() => {
      listener.dispose();
      reject(new Error(`Timed out waiting for ${code || 'no diagnostics'}: ${JSON.stringify(vscode.languages.getDiagnostics(uri))}`));
    }, 8000);
    const listener = vscode.languages.onDidChangeDiagnostics(event => {
      if (!event.uris.some(item => item.toString() === uri.toString())) return;
      const reports = vscode.languages.getDiagnostics(uri).filter(item => item.source === 'OptML');
      if (code ? reports[0]?.code !== code : reports.length !== 0) return;
      clearTimeout(timer);
      listener.dispose();
      resolve(reports[0]);
    });
  });
}

exports.run = async () => {
  const dir = await fs.mkdtemp(path.join(os.tmpdir(), 'OptML editor '));
  const uri = vscode.Uri.file(path.join(dir, 'sample.opt'));
  const source = 'import Stdlib\nopen Stdlib\ndef main: int = if String.equal "\u{1d11e}" "" then true else 1';
  try {
    await fs.writeFile(uri.fsPath, source);
    const initial = diagnostics(uri, 'E0301');
    const doc = await vscode.workspace.openTextDocument(uri);
    const editor = await vscode.window.showTextDocument(doc);
    assert.equal(doc.languageId, 'optml');
    const report = await initial;
    assert.equal(doc.getText(report.range), 'true');
    const position = doc.positionAt(source.indexOf('equal') + 2);
    const completions = await vscode.commands.executeCommand('vscode.executeCompletionItemProvider', uri, position);
    assert.ok(completions.items.some(item => item.label === 'equal'));
    const hovers = await vscode.commands.executeCommand('vscode.executeHoverProvider', uri, position);
    assert.ok(hovers.some(hover => hover.contents.some(content =>
      content.value.includes('val equal:') && content.value.includes('byte for byte'))));
    const cleared = diagnostics(uri, null);
    assert.ok(await editor.edit(edit => edit.replace(report.range, '42')));
    await cleared;
    assert.ok(doc.isDirty);
    await vscode.commands.executeCommand('workbench.action.revertAndCloseActiveEditor');
  } finally {
    await fs.rm(dir, { recursive: true, force: true });
  }
};