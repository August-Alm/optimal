const vscode = require('vscode');
const { LanguageClient } = require('vscode-languageclient/node');

let client;

async function activate(context) {
  async function start() {
    const settings = vscode.workspace.getConfiguration('optml');
    const command = settings.get('serverPath') || context.asAbsolutePath('server/optml-lsp');
    client = new LanguageClient('optml', 'OptML', {
      command, args: ['-I', context.asAbsolutePath('server/stdlib')]
    }, {
      documentSelector: [{ scheme: 'file', language: 'optml' }],
      initializationOptions: { libraryPaths: settings.get('libraryPaths') }
    });
    await client.start();
  }
  context.subscriptions.push(vscode.commands.registerCommand('optml.restart', async () => {
    await deactivate();
    await start();
  }));
  await start();
}

async function deactivate() {
  const current = client;
  client = undefined;
  if (current?.needsStop()) await current.dispose();
}

module.exports = { activate, deactivate };