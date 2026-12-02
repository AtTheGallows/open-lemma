/* Shared by the build (Node) and the browser. No dependencies. */
(function (g) {
  const esc = (s) => String(s ?? '').replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
  const MATH = /(\$\$[\s\S]*?\$\$|\\\[[\s\S]*?\\\]|\\\([\s\S]*?\\\)|\$[^$\n]+?\$)/g;

  // Turn a statement (plain text with LaTeX and light markdown) into safe HTML.
  // Math is left untouched for KaTeX auto-render.
  function statementHtml(text) {
    const keep = [];
    let t = String(text || '').replace(/\r/g, '').replace(/\\\$/g, '\u0001').replace(MATH, (m) => { keep.push(m); return `\u0000${keep.length - 1}\u0000`; });
    t = esc(t)
      .replace(/\\label\{[^}]*\}/g, '')
      .replace(/\*\*([^*\n]+)\*\*/g, '<strong>$1</strong>')
      .replace(/\\(?:emph|textit)\{([^{}]*)\}/g, '<em>$1</em>')
      .replace(/\\textbf\{([^{}]*)\}/g, '<strong>$1</strong>')
      .replace(/`([^`\n]+)`/g, '<code>$1</code>')
      .replace(/(^|[\s(])\*([^*\s][^*\n]*?)\*(?=[\s).,;:]|$)/g, '$1<em>$2</em>');
    const paras = t.split(/\n\s*\n/).map((p) => p.trim()).filter(Boolean).map((p) => {
      const lines = p.split('\n').map((l) => l.trim());
      let out = '';
      lines.forEach((l, i) => {
        const item = /^(?:[-*•]\s|\(?[0-9a-zA-Z]{1,3}[.)]\s|\([ivx]+\)\s)/.test(l);
        out += (i === 0 ? '' : item ? '<br>' : ' ') + l;
      });
      return `<p>${out}</p>`;
    });
    // an escaped dollar sign gets its own node, so the math renderer never pairs it with another one
    return paras.join('').replace(/\u0000(\d+)\u0000/g, (_, i) => esc(keep[+i]).replace(/\u0001/g, '\\$')).replace(/\u0001/g, '<span>$</span>');
  }

  const STATUS = ['Open', 'Settled in Lean', 'Confirmed by authors'];
  const hashId = (id) => 'p-' + id.replace(/\./g, '-');
  function authorsShort(a) {
    if (!a || !a.length) return '';
    const last = (n) => n.trim().split(/\s+/).slice(-1)[0];
    if (a.length === 1) return a[0];
    if (a.length <= 3) return a.map(last).join(', ');
    return last(a[0]) + ' et al.';
  }
  function problemName(p) {
    const n = parseInt(p.id.split('-').pop(), 10);
    if (p.attribution) return p.attribution;
    if (p.lean && p.label) return p.label.split('.').pop().replace(/_/g, ' ');
    return `Conjecture ${n}`;
  }

  function badges(p) {
    const b = [];
    if (p.status === 'verified') b.push(['ok', 'Settled in Lean', 'A Lean 4 proof of the result compiles against the fixed statement with only the standard axioms.']);
    else if (p.status === 'confirmed') b.push(['ok', 'Confirmed by authors', 'Lean-verified and confirmed by the authors of the paper.']);
    else if (p.status === 'review') b.push(['open', '🟡 Lean proof, cross-check pending', 'A Lean proof compiles. The second formalization of the statement or the prior-work search is not finished.']);
    else if (p.status === 'candidate') b.push(['open', p.tier === 'script' ? '🟢 Counterexample confirmed by script' : '⬜ Checked by agents only', p.tier === 'script' ? 'An independent script with exact arithmetic confirms the counterexample. No Lean proof yet.' : 'Reviewed by agents. Not checked by Lean or by an independent script.']);
    else b.push(['open', 'Open', 'No verified solution on record here.']);
    if (p.formal === 'double') b.push(['quiet', 'Formalized twice', 'Two independent Lean formalizations of the statement, proved equivalent.']);
    else if (p.formal === 'single') b.push(['quiet', 'Lean statement', 'A Lean statement exists, written once. Not yet cross-checked by a second formalization.']);
    else b.push(['warn', 'Informal statement only', 'Transcribed from the paper by an agent. Not yet formalized in Lean. Check it against the paper.']);
    if (p.novelty !== 'clear') b.push(['warn', 'Novelty unchecked', 'No prior-work search has been completed. It may already be solved somewhere.']);
    else b.push(['quiet', 'Prior-work search clean', 'A search of arXiv, Semantic Scholar, OpenAlex, Zenodo and GitHub found no earlier resolution.']);
    if (!p.self_contained) b.push(['quiet', 'Needs the paper', 'The statement relies on definitions from the paper.']);
    if (p.well_known) b.push(['quiet', 'Well known', 'A named or widely studied problem. Expect it to be hard.']);
    return b.map(([k, label, tip]) => `<span class="badge badge-${k}" title="${esc(tip)}">${label}</span>`).join('');
  }

  // One problem, as shown on a paper page and in the side panel.
  function problemHtml(p, cfg, opts) {
    opts = opts || {};
    const solved = p.status === 'verified' || p.status === 'confirmed', claimed = solved || p.status === 'review' || p.status === 'candidate';
    let h = `<article class="problem${opts.focus ? ' is-focus' : ''}" id="c${p.id.split('-').pop()}">`;
    h += `<header class="problem-head"><h3><span class="pid">${esc(p.id)}</span> ${esc(problemName(p))}</h3><div class="badges">${badges(p)}</div></header>`;
    if (claimed) {
      h += `<div class="outcome"><strong>${esc(p.outcome || 'Settled')}</strong><span>by ${esc(p.solver || 'unknown')}${p.agent ? ' with ' + esc(p.agent) : ''}, authors ${p.authors === 'confirmed' ? 'confirmed' : p.authors === 'notified' ? 'notified, awaiting reply' : 'not yet notified'}</span><span class="links">${p.result_url ? `<a href="${esc(p.result_url)}">Write-up</a>` : ''}${p.lean_url ? `<a href="${esc(p.lean_url)}">Lean files</a>` : ''}</span></div>`;
    }
    h += `<div class="statement">${statementHtml(p.statement)}</div>`;
    if (p.lean) h += `<div class="lean"><div class="lean-head"><span>Lean 4 statement</span>${p.lean_url ? `<a href="${esc(p.lean_url)}" target="_blank" rel="noopener">formal-conjectures ↗</a>` : ''}</div><pre>${esc(p.lean)}</pre></div>`;
    if (p.source_tex) h += `<details class="source"><summary>As written in the paper (LaTeX source${p.label ? ', ' + esc(p.label) : ''})</summary><pre>${esc(p.source_tex)}</pre></details>`;
    if (!claimed) h += `<div class="take"><button type="button" class="btn" data-connect="${esc(p.id)}">Solve with your agent</button></div>`;
    return h + '</article>';
  }

  g.OL = { esc, statementHtml, STATUS, hashId, authorsShort, problemName, badges, problemHtml };
})(typeof window !== 'undefined' ? window : globalThis);
