const library = document.querySelector('#sidebar a[href$="library.html"]');
const toggle = library?.parentElement.querySelector('a.toggle');
if (toggle) {
  const chapter = library.parentElement;
  const modules = chapter.nextElementSibling.querySelector('ol');
  const overview = document.createElement('li');
  overview.className = 'chapter-item';
  const link = library.cloneNode(false);
  link.textContent = 'Overview';
  overview.append(link);
  modules.prepend(overview);

  const sync = () => library.setAttribute('aria-expanded', chapter.classList.contains('expanded'));
  library.setAttribute('role', 'button');
  library.addEventListener('click', event => {
    event.preventDefault();
    toggle.click();
  });
  library.addEventListener('keydown', event => {
    if (event.key === ' ') {
      event.preventDefault();
      toggle.click();
    }
  });
  toggle.addEventListener('click', sync);
  sync();
}

hljs.registerLanguage('optml', language => ({
  keywords: {
    keyword: 'def val and external type module signature sig functor struct end import open fun match with let if then else do return',
    literal: 'true false',
    built_in: 'int float string bool unit'
  },
  contains: [
    language.C_LINE_COMMENT_MODE,
    language.COMMENT(/\(\*\*/, /\*\)/),
    language.QUOTE_STRING_MODE,
    language.C_NUMBER_MODE,
    { className: 'meta', begin: /@total\b/ },
    { className: 'type', begin: /'[a-z_]\w*|\b[A-Z]\w*/ },
    { className: 'symbol', begin: /->|=>|\|>|\+\+/ }
  ]
}));

for (const block of document.querySelectorAll('code.language-optml')) {
  block.textContent = block.textContent;
  hljs.highlightBlock(block);
}

const diagrams = document.querySelectorAll('code.language-mermaid');
if (diagrams.length) {
  const script = document.createElement('script');
  script.src = new URL('../mermaid.min.js', document.currentScript.src);
  script.onload = () => {
    mermaid.initialize({ startOnLoad: false, theme: 'neutral' });
    for (const block of diagrams) {
      const diagram = document.createElement('div');
      diagram.className = 'mermaid';
      diagram.textContent = block.textContent;
      block.closest('pre').replaceWith(diagram);
    }
    mermaid.run();
  };
  document.head.append(script);
}