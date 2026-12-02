// Statement clean-up applied to every source at build time, so nothing reaches the page as raw markup:
// wiki markup, LaTeX text commands and environments outside math, and formulas that came without delimiters.
import { createRequire } from 'node:module';
const katex = createRequire(import.meta.url)('katex');

const MATH = /(\$\$[\s\S]*?\$\$|\\\[[\s\S]*?\\\]|\\\([\s\S]*?\\\)|\$[^$\n]+?\$)/g;
const parses = (tex) => { try { katex.renderToString(tex, { throwOnError: true, strict: false }); return true; } catch (e) { return false; } };
const depth = (s) => { let d = 0; for (let i = 0; i < s.length; i++) { const c = s[i]; if (c === '\\') { i++; continue; } if (c === '{') d++; else if (c === '}') d--; } return d; };
const parens = (s) => { let d = 0; for (const c of s) { if (c === '(' || c === '[') d++; else if (c === ')' || c === ']') d--; } return d; };

function wiki(t) {
  t = t.replace(/<math[^>]*>([\s\S]*?)<\/math>/g, (_, m) => '$' + m.replace(/\s+/g, ' ').trim() + '$');
  t = t.replace(/<ref[^>]*\/>/g, '').replace(/<ref[^>]*>[\s\S]*?<\/ref>/g, '').replace(/<ref[\s\S]*$/, '');
  for (let i = 0; i < 6 && /\{\{[^{}]*\}\}/.test(t); i++) t = t.replace(/\{\{[^{}]*\}\}/g, '');
  t = t.replace(/\{\{[\s\S]*$/, '');
  t = t.replace(/\[\[(?:[^\]|]*\|)?([^\]]*)\]\]/g, '$1').replace(/'''?/g, '').replace(/<\/?(?:sub|sup|nowiki|small|i|b)>/g, '');
  return t;
}

// LaTeX that is prose, not math: environments, references, spacing.
function prose(t) {
  t = t.replace(/\\begin\{(equation|displaymath)\*?\}([\s\S]*?)\\end\{\1\*?\}/g, (_, e, m) => '$$' + m.replace(/\\label\{[^}]*\}/g, '').trim() + '$$');
  t = t.replace(/\\begin\{(align|gather|multline|eqnarray|flalign)\*?\}([\s\S]*?)\\end\{\1\*?\}/g, (_, e, m) => '$$\\begin{aligned}' + m.replace(/\\label\{[^}]*\}/g, '').replace(/\\(?:nonumber|notag)\b/g, '').trim() + '\\end{aligned}$$');
  return t;
}
function text(t) {
  return t
    .replace(/\\begin\{(?:enumerate|itemize|description)\}(?:\[[^\]]*\])?/g, '\n').replace(/\\end\{(?:enumerate|itemize|description)\}/g, '\n')
    .replace(/\\item\s*(?:\[([^\]]*)\])?\s*/g, (_, l) => '\n- ' + (l ? l + ' ' : ''))
    .replace(/\\begin\{(?:conjecture|problem|question|theorem|definition|remark|proof|center|quote)\}(?:\[[^\]]*\])?/g, '').replace(/\\end\{(?:conjecture|problem|question|theorem|definition|remark|proof|center|quote)\}/g, '')
    .replace(/\\(?:paragraph|subsection|section)\*?\{([^{}]*)\}/g, '**$1**').replace(/\\label\[[^\]]*\]\{[^}]*\}/g, '')
    .replace(/\\cite[tp]?\*?\[([^\]]*)\]\{[^}]*\}/g, '$1').replace(/\s*\\cite[tp]?\*?\{[^}]*\}/g, '')
    .replace(/(?:[~ ]|\b)\(?\\(?:eq|c|C|auto)?ref\{[^}]*\}\)?/g, '').replace(/\\label\{[^}]*\}/g, '')
    .replace(/\\(?:textup|textrm|textnormal|textsc|textsf|mbox|text)\{([^{}]*)\}/g, '$1')
    .replace(/\\(?:noindent|medskip|smallskip|bigskip|newline|par|centering|displaystyle)\b\s*/g, ' ')
    .replace(/\\(?:quad|qquad|,|;|:|!| )/g, ' ').replace(/\\\\(?:\[[^\]]*\])?/g, '\n')
    .replace(/([A-Za-zÀ-ÿ.)\d])~(?=[\w\\$(\[])/g, '$1 ').replace(/\\([%&#])/g, '$1')
    .replace(/\(\s*\)/g, '').replace(/[ \t]+([.,;:])/g, '$1').replace(/[ \t]{2,}/g, ' ');
}

// Formulas that arrived without $…$: wrap each run of math-looking tokens, but only if KaTeX can parse it.
const mathy = (w) => /\\[a-zA-Z]+|[_^]/.test(w) && !/^\\(?:emph|textit|textbf|S|P|"|'|`|ss|o|aa|ae|oe|l|c|v|u|H|k)\b/.test(w) && !/^https?:|^www\.|\w_\w+_\w|^[a-z]{2,}(?:_[a-z0-9]{2,})+[.,;:)]*$/i.test(w.replace(/\\[a-zA-Z]+/g, ''));
const glue = (w) => /^(?:[=<>+\-*/|,:]|[<>]=|\d+|[A-Za-z]|[([]?[A-Za-z0-9][)\]]?[,.]?|\\[a-zA-Z]+)$/.test(w);
function bare(t) {
  return t.split('\n').map((line) => {
    const w = line.split(/( +)/); const out = [];
    for (let i = 0; i < w.length; i++) {
      if (!w[i].trim() || !mathy(w[i])) { out.push(w[i]); continue; }
      let j = i, run = w[i];
      for (;;) {
        // keep going while braces are open, or while the next word is math or a connector followed by math
        let k = j + 2; if (k >= w.length) break;
        if (depth(run) > 0 || mathy(w[k])) { run += w[j + 1] + w[k]; j = k; continue; }
        let m = k; while (m < w.length && m - j <= 6 && w[m].trim() && glue(w[m]) && !mathy(w[m])) m += 2;
        if (m < w.length && m > k && m - j <= 8 && mathy(w[m])) { for (let q = j + 1; q <= m; q++) run += w[q]; j = m; continue; }
        break;
      }
      // punctuation and unbalanced brackets at the edges belong to the sentence
      let pre = '', post = '';
      for (;;) { const m = /[.,;:!?]+$/.exec(run); if (m) { post = m[0] + post; run = run.slice(0, -m[0].length); continue; } if (/[)\]]$/.test(run) && parens(run) < 0) { post = run.slice(-1) + post; run = run.slice(0, -1); continue; } break; }
      while (/^[([]/.test(run) && parens(run) > 0) { pre += run[0]; run = run.slice(1); }
      if (run && depth(run) === 0 && parses(run)) out.push(pre + '$' + run + '$' + post); else out.push(pre + run + post);
      i = j;
    }
    return out.join('');
  }).join('\n');
}

export function cleanStatement(raw, source) {
  let t = String(raw || '').replace(/\r/g, '');
  if (source === 'oeis') return t; // OEIS comments use the OEIS's own plain-text notation; left as written
  if (/<math|<ref|\{\{/.test(t)) t = wiki(t);
  const money = []; t = t.replace(/\\\$/g, () => { money.push(1); return '\u0001'; });
  // a lone dollar sign followed by a number is a prize, not math
  if (((t.match(/\$/g) || []).length) % 2) t = t.replace(/\$(?=\d[\d,]*(?:[\s.,;)]|$))/g, '\u0001');
  t = prose(t);
  const keep = []; t = t.replace(/`[^`\n]+`/g, (m) => { keep.push(m); return `\u0000${keep.length - 1}\u0000`; }).replace(MATH, (m) => { keep.push(m); return `\u0000${keep.length - 1}\u0000`; });
  if (/\\[a-zA-Z]|[_^]\{|~/.test(t)) { t = text(t); t = bare(t); }
  t = t.replace(/\u0000(\d+)\u0000/g, (_, i) => keep[+i]).replace(/\u0001/g, '\\$');
  return t.replace(/\n{3,}/g, '\n\n').trim();
}
