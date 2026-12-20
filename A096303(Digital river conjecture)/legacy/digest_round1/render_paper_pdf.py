# -*- coding: utf-8 -*-
"""Render digest3_paper.tex directly to an AMS-article-styled PDF
(digest3_paper.pdf) via KaTeX + headless Google Chrome.

Because no local pdflatex/xelatex is installed on this host, this parses
digest3_paper.tex directly (resolving macros, theorem numbering, labels/refs,
equations, align, tables, lists, and proofs) and typesets all mathematics with
real KaTeX fonts.
"""
from __future__ import annotations

import html
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / "_build"
BUILD.mkdir(exist_ok=True)
TEX = ROOT / "digest3_paper.tex"
HTML_OUT = BUILD / "digest3_paper.html"
PDF_OUT = ROOT / "digest3_paper.pdf"
CHROME = Path(r"C:\Program Files\Google\Chrome\Application\chrome.exe")

# Macros used in digest3_paper.tex (expand in math before passing to KaTeX)
MACROS_JS = r"""{
  "\\bits": "\\operatorname{bits}",
  "\\ceil": "\\lceil #1 \\rceil",
  "\\floor": "\\lfloor #1 \\rfloor",
  "\\R": "\\mathcal{R}",
  "\\Z": "\\mathbb{Z}",
  "\\N": "\\mathbb{N}"
}"""


def strip_comments(s: str) -> str:
    return re.sub(r'(?<!\\)%.*', '', s)


def extract_body(tex: str) -> str:
    m = re.search(r'\\begin\{document\}(.*)\\end\{document\}', tex, flags=re.S)
    if not m:
        raise ValueError("Missing document body")
    return m.group(1)


def find_matching_brace(s: str, start: int) -> int:
    """s[start] == '{'. Return index of matching '}'."""
    depth = 0
    i = start
    while i < len(s):
        if s[i] == '\\' and i + 1 < len(s):
            i += 2
            continue
        if s[i] == '{':
            depth += 1
        elif s[i] == '}':
            depth -= 1
            if depth == 0:
                return i
        i += 1
    raise ValueError(f"Unmatched brace at {start}: {s[start:start+40]!r}")


def replace_cmd1(s: str, cmd: str, fn) -> str:
    pat = '\\' + cmd + '{'
    out = []
    i = 0
    while True:
        j = s.find(pat, i)
        if j == -1:
            out.append(s[i:])
            break
        # Ensure cmd isn't a prefix of a longer command (if followed by alpha)
        out.append(s[i:j])
        bstart = j + len(pat) - 1
        bend = find_matching_brace(s, bstart)
        arg = s[bstart + 1:bend]
        out.append(fn(arg))
        i = bend + 1
    return ''.join(out)


def html_esc_math(raw: str) -> str:
    """Escape <, >, & ONLY so HTML parser never swallows math; KaTeX decodes entities."""
    return raw.replace('&', '&amp;').replace('<', '&lt;').replace('>', '&gt;')


def split_top_level_rows(s: str) -> list[str]:
    """Split LaTeX rows on '\\\\' outside nested \\begin{...}...\\end{...}."""
    rows: list[str] = []
    cur: list[str] = []
    depth = 0
    i = 0
    while i < len(s):
        if s.startswith(r'\begin{', i):
            depth += 1
            cur.append(r'\begin{')
            i += 7
            continue
        if s.startswith(r'\end{', i):
            depth = max(0, depth - 1)
            cur.append(r'\end{')
            i += 5
            continue
        if depth == 0 and s[i:i + 2] == r'\\':
            row = ''.join(cur).strip()
            if row:
                rows.append(row)
            cur = []
            i += 2
            continue
        cur.append(s[i])
        i += 1
    tail = ''.join(cur).strip()
    if tail:
        rows.append(tail)
    return rows


def protect_math(s: str) -> tuple[str, dict[str, str]]:
    """Replace inline $...$ and display \\[...\\] with placeholders, HTML-escaped."""
    store: dict[str, str] = {}
    counter = [0]

    def put(raw: str) -> str:
        k = f"\x00MATH{counter[0]}\x00"
        counter[0] += 1
        store[k] = raw
        return k

    # Display \[ ... \]
    s = re.sub(
        r'\\\[(.*?)\\\]',
        lambda m: put(f'<div class="disp">\\[{html_esc_math(m.group(1).strip())}\\]</div>'),
        s, flags=re.S
    )
    # Inline $...$ (not escaped \$)
    out = []
    i = 0
    while i < len(s):
        if s[i] == '\\' and i + 1 < len(s) and s[i + 1] == '$':
            out.append('$')
            i += 2
            continue
        if s[i] == '$':
            j = i + 1
            while j < len(s):
                if s[j] == '\\' and j + 1 < len(s):
                    j += 2
                    continue
                if s[j] == '$':
                    break
                j += 1
            inner = s[i + 1:j]
            out.append(put(f'\\({html_esc_math(inner)}\\)'))
            i = j + 1
            continue
        out.append(s[i])
        i += 1
    return ''.join(out), store


def convert_tex_to_html(tex: str) -> str:
    body = strip_comments(extract_body(tex))

    # Build label registry in exact order of appearance
    labels: dict[str, str] = {}
    eq_num = 0
    thm_num = 0
    sec_num = 0
    in_appendix = False
    app_idx = 0

    # First pass: number sections, appendices, theorems, equations, (C1)-(C7)
    thm_envs = {'theorem': 'Theorem', 'lemma': 'Lemma', 'proposition': 'Proposition',
                'corollary': 'Corollary', 'definition': 'Definition', 'remark': 'Remark'}

    # Assign labels via sequential token scan
    tok_re = re.compile(
        r'\\appendix\b'
        r'|\\section\{([^}]*)\}'
        r'|\\begin\{(theorem|lemma|proposition|corollary|definition|remark)\}(?:\[[^\]]*\])?'
        r'|\\begin\{equation\}'
        r'|\\begin\{align\}'
        r'|\\end\{align\}'
        r'|\\item\\label\{([^}]+)\}'
        r'|\\label\{([^}]+)\}'
        r'|\\\\'
    )
    in_align = False
    last_num = ''
    c_num = 0
    # Track pending equation numbers per align row
    eq_row_nums: dict[int, int] = {}
    # Simpler accurate pass: find each block with regex
    # 1) Sections & appendix
    pos = 0
    cur_type = None
    in_enum_c = False

    # Tokenize top-level events
    scan_re = re.compile(
        r'(\\appendix\b)'
        r'|(\\section\*?\{)'
        r'|(\\begin\{(?:theorem|lemma|proposition|corollary|definition|remark)\})'
        r'|(\\begin\{equation\})'
        r'|(\\begin\{align\})'
        r'|(\\end\{align\})'
        r'|(\\begin\{enumerate\}\[label=\\textbf\{\(C\\arabic\*\)\}\])'
        r'|(\\end\{enumerate\})'
        r'|(\\item\\label\{([^}]+)\})'
        r'|(\\label\{([^}]+)\})'
    )
    pending_c = False
    for m in scan_re.finditer(body):
        if m.group(1):
            in_appendix = True
        elif m.group(2):
            if in_appendix:
                app_idx += 1
                last_num = chr(ord('A') + app_idx - 1)
            else:
                sec_num += 1
                last_num = str(sec_num)
        elif m.group(3):
            thm_num += 1
            last_num = str(thm_num)
        elif m.group(4):
            eq_num += 1
            last_num = str(eq_num)
        elif m.group(5):
            in_align = True
        elif m.group(6):
            in_align = False
        elif m.group(7):
            in_enum_c = True
            c_num = 0
        elif m.group(8):
            in_enum_c = False
        elif m.group(9):
            if in_enum_c:
                c_num += 1
                labels[m.group(10)] = f'(C{c_num})'
        elif m.group(11):
            lbl = m.group(12)
            if in_align:
                eq_num += 1
                labels[lbl] = str(eq_num)
            else:
                labels[lbl] = last_num

    # Replace \eqref and \ref
    def repl_eqref(m):
        k = m.group(1)
        return f'({labels.get(k, "?")})'

    def repl_ref(m):
        k = m.group(1)
        return labels.get(k, '?')

    # Convert equation environments BEFORE protecting math
    eq_counter = [0]
    def repl_equation(m):
        inner = m.group(1).strip()
        lbl_m = re.search(r'\\label\{([^}]+)\}', inner)
        if lbl_m:
            num = labels[lbl_m.group(1)]
            inner = inner.replace(lbl_m.group(0), '').strip()
        else:
            eq_counter[0] += 1
            num = str(eq_counter[0])
        return f'\n<div class="eqrow"><div class="eqmath">\\[{html_esc_math(inner)}\\]</div><div class="eqtag">({num})</div></div>\n'

    def repl_align(m):
        inner = m.group(1).strip()
        rows = split_top_level_rows(inner)
        out_rows = []
        for r in rows:
            lbl_m = re.search(r'\\label\{([^}]+)\}', r)
            num = ''
            if lbl_m:
                num = f'({labels[lbl_m.group(1)]})'
                r = r.replace(lbl_m.group(0), '').strip()
            parts: list[str] = []
            cur: list[str] = []
            depth = 0
            idx = 0
            while idx < len(r):
                if r.startswith(r'\begin{', idx):
                    depth += 1
                    cur.append(r'\begin{')
                    idx += 7
                    continue
                if r.startswith(r'\end{', idx):
                    depth = max(0, depth - 1)
                    cur.append(r'\end{')
                    idx += 5
                    continue
                if depth == 0 and r[idx] == '&':
                    parts.append(''.join(cur).strip())
                    cur = []
                    idx += 1
                    continue
                cur.append(r[idx])
                idx += 1
            parts.append(''.join(cur).strip())

            if len(parts) == 2:
                lhs, rhs = html_esc_math(parts[0]), html_esc_math(parts[1])
                out_rows.append(f'<tr><td class="al-l">\\({lhs}\\)</td><td class="al-r">\\({rhs}\\)</td><td class="eqtag">{num}</td></tr>')
            elif len(parts) == 4:
                out_rows.append(
                    f'<tr><td class="al-l">\\({html_esc_math(parts[0])}\\)</td>'
                    f'<td class="al-r">\\({html_esc_math(parts[1])}\\) &nbsp;&nbsp; \\({html_esc_math(parts[2])}\\) \\({html_esc_math(parts[3])}\\)</td>'
                    f'<td class="eqtag">{num}</td></tr>'
                )
            else:
                out_rows.append(f'<tr><td colspan="2" class="al-l">\\({html_esc_math(r)}\\)</td><td class="eqtag">{num}</td></tr>')
        return '\n<table class="aligntbl">' + ''.join(out_rows) + '</table>\n'

    # Strip \maketitle and build header
    body = body.replace(r'\maketitle', '')
    body = re.sub(r'\\begin\{equation\}(.*?)\\end\{equation\}', repl_equation, body, flags=re.S)
    body = re.sub(r'\\begin\{align\}(.*?)\\end\{align\}', repl_align, body, flags=re.S)

    # Protect math now (excluding our already-emitted eqrow/aligntbl which contain \[ \] and \( \))
    # Instead, protect raw display \[ \] and inline $...$
    # First protect emitted tags
    html_blocks: dict[str, str] = {}
    hcnt = [0]
    def save_html(m):
        k = f'\x00BLK{hcnt[0]}\x00'
        hcnt[0] += 1
        html_blocks[k] = m.group(0)
        return k

    body = re.sub(r'<div class="eqrow">.*?</div></div>', save_html, body, flags=re.S)
    body = re.sub(r'<table class="aligntbl">.*?</table>', save_html, body, flags=re.S)

    body, math_store = protect_math(body)

    # Remove remaining \label{...}
    body = re.sub(r'\\label\{[^}]+\}', '', body)
    body = re.sub(r'\\eqref\{([^}]+)\}', repl_eqref, body)
    body = re.sub(r'\\ref\{([^}]+)\}', repl_ref, body)

    # Remove \appendix marker and track section lettering
    sec_i = [0]
    app_mode = [False]
    app_i = [0]
    def repl_sec(m):
        if app_mode[0]:
            app_i[0] += 1
            letter = chr(ord('A') + app_i[0] - 1)
            return f'<h2>Appendix {letter}. {m.group(1)}</h2>'
        sec_i[0] += 1
        return f'<h2><span class="secn">{sec_i[0]}</span>{m.group(1)}</h2>'

    def handle_appendix(text: str) -> str:
        parts = text.split(r'\appendix')
        res = replace_cmd1(parts[0], 'section', lambda a: (sec_i.__setitem__(0, sec_i[0]+1) or '') + f'<h2><span class="secn">{sec_i[0]}.</span> {a}</h2>')
        if len(parts) > 1:
            app_mode[0] = True
            res += '<hr class="appsep"/>' + replace_cmd1(parts[1], 'section', lambda a: (app_i.__setitem__(0, app_i[0]+1) or '') + f'<h2>Appendix {chr(ord("A")+app_i[0]-1)}. {a}</h2>')
        return res

    body = handle_appendix(body)

    # Abstract
    body = re.sub(
        r'\\begin\{abstract\}(.*?)\\end\{abstract\}',
        lambda m: f'<div class="abstract"><div class="abs-title">ABSTRACT</div>{m.group(1).strip()}</div>',
        body, flags=re.S
    )

    # Theorem-like environments (sequential numbering!)
    tcnt = [0]
    def repl_thm_open(m):
        kind = m.group(1)
        opt = m.group(2)
        tcnt[0] += 1
        title = f'{thm_envs[kind]} {tcnt[0]}'
        if opt:
            title += f' ({opt})'
        cls = 'thm defn' if kind in ('definition', 'remark') else 'thm'
        return f'\n<div class="{cls}"><span class="thm-head">{title}.</span> '

    body = re.sub(
        r'\\begin\{(theorem|lemma|proposition|corollary|definition|remark)\}(?:\[([^\]]*)\])?',
        repl_thm_open, body
    )
    body = re.sub(
        r'\\end\{(theorem|lemma|proposition|corollary|definition|remark)\}',
        '</div>\n', body
    )

    # Proofs
    body = re.sub(
        r'\\begin\{proof\}(?:\[([^\]]*)\])?',
        lambda m: f'\n<div class="proof"><span class="prf-head">{m.group(1) if m.group(1) else "Proof"}.</span> ',
        body
    )
    body = body.replace(r'\end{proof}', ' <span class="qed">&#9633;</span></div>\n')

    # Paragraphs
    body = replace_cmd1(body, 'paragraph', lambda a: f'<p class="para"><b>{a}</b> ')

    # Inline formatting
    body = replace_cmd1(body, 'textbf', lambda a: f'<strong>{a}</strong>')
    body = replace_cmd1(body, 'emph', lambda a: f'<em>{a}</em>')
    body = replace_cmd1(body, 'textup', lambda a: f'<span class="up">{a}</span>')
    body = replace_cmd1(body, 'texttt', lambda a: f'<code>{a}</code>')
    body = replace_cmd1(body, 'noindent', lambda a: a)
    # Tables (center + tabular) — MUST run BEFORE replacing '~' with '&nbsp;'!
    def repl_tabular(m):
        inner = m.group(1)
        inner = inner.replace(r'\toprule', '').replace(r'\midrule', '').replace(r'\bottomrule', '')
        rows = [r.strip() for r in re.split(r'\\\\', inner) if r.strip()]
        html_rows = []
        for idx, r in enumerate(rows):
            cells = [c.strip() for c in r.split('&')]
            tag = 'th' if idx == 0 else 'td'
            html_rows.append('<tr>' + ''.join(f'<{tag}>{c}</{tag}>' for c in cells) + '</tr>')
        return '<table class="book">' + ''.join(html_rows) + '</table>'

    body = re.sub(r'\\begin\{center\}\s*\\begin\{tabular\}\{[^}]+\}(.*?)\\end\{tabular\}\s*\\end\{center\}',
                  repl_tabular, body, flags=re.S)

    # Lists (convert BEFORE replace_cmd1 wouldn't matter since math already protected,
    # handle [label=...] using regex on raw LaTeX)
    def repl_enum_opt(m):
        opt = m.group(1)
        if 'C' in opt and 'arabic' in opt:
            return '<ol class="chklist">'
        if 'alph' in opt:
            return '<ol class="alphlist">'
        return '<ol class="numlist">'

    def convert_lists(s: str) -> str:
        s = re.sub(r'\\begin\{enumerate\}\[([^\]]*)\]', repl_enum_opt, s)
        s = s.replace(r'\begin{enumerate}', '<ol class="numlist">')
        s = s.replace(r'\end{enumerate}', '</ol>')
        s = s.replace(r'\begin{itemize}', '<ul>')
        s = s.replace(r'\end{itemize}', '</ul>')
        s = re.sub(r'\\item\b', '</li><li>', s)
        s = re.sub(r'(<(?:ol[^>]*|ul)>)\s*</li>', r'\1', s)
        s = re.sub(r'\s*(</(?:ol|ul)>)', r'</li>\1', s)
        s = re.sub(r'<li>\s*</li>', '', s)
        return s

    body = body.replace(r'\noindent', '')
    body = body.replace(r'\_', '_')
    body = body.replace('---', '&mdash;')
    body = body.replace('--', '&ndash;')
    body = body.replace('~', '&nbsp;')
    body = body.replace('``', '&ldquo;').replace("''", '&rdquo;')

    body = convert_lists(body)

    # Paragraph breaks for plain blank lines outside block tags
    parts = re.split(r'\n\s*\n', body)
    p_out = []
    block_starts = ('<h2', '<div', '<table', '<ul', '<ol', '<hr', '<p class=', '\x00BLK')
    for part in parts:
        st = part.strip()
        if not st:
            continue
        if st.startswith(block_starts):
            p_out.append(st)
        elif st.startswith('</div>'):
            p_out.append(st)
        else:
            p_out.append(f'<p>{st}</p>')
    body = '\n'.join(p_out)

    # Fix stray <p> wrapping closing </div> or starting after </div>
    body = re.sub(r'<p>\s*(</?(?:div|table|ul|ol|h2))', r'\1', body)

    # Restore math and html blocks
    for k, v in html_blocks.items():
        body = body.replace(k, v)
    for k, v in math_store.items():
        body = body.replace(k, v)

    # Final cleanup of stray LaTeX spacing
    body = body.replace(r'\;', ' ').replace(r'\,', '').replace(r'\ ', ' ')
    body = body.replace('</p>\n<p class="para">', '</p>\n<p class="para">')

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<title>Coalescence of Binary Digital Rivers (OEIS A096303)</title>
<link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.css">
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js"></script>
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/contrib/auto-render.min.js"></script>
<script>
document.addEventListener("DOMContentLoaded", function() {{
  renderMathInElement(document.body, {{
    delimiters: [
      {{left: "\\\\[", right: "\\\\]", display: true}},
      {{left: "\\\\(", right: "\\\\)", display: false}}
    ],
    macros: {MACROS_JS},
    throwOnError: false,
    strict: false
  }});
}});
</script>
<style>
@page {{
  size: A4 portrait;
  margin: 21mm 20mm 21mm 20mm;
  @top-left {{
    content: "Coalescence of binary digital rivers (OEIS A096303)";
    font-family: 'Georgia', serif;
    font-size: 7.8pt;
    font-style: italic;
    color: #475569;
  }}
  @top-right {{
    content: "Digest 3 / Formal exposition";
    font-family: 'Georgia', serif;
    font-size: 7.8pt;
    color: #475569;
  }}
  @bottom-center {{
    content: counter(page);
    font-family: 'Georgia', serif;
    font-size: 8.8pt;
    color: #1E293B;
  }}
}}
@page :first {{
  @top-left {{ content: none; }}
  @top-right {{ content: none; }}
}}
* {{ box-sizing: border-box; }}
body {{
  font-family: 'Georgia', 'Cambria', 'Times New Roman', serif;
  font-size: 9.8pt;
  line-height: 1.48;
  color: #111827;
  margin: 0;
  padding: 0;
  text-align: justify;
  hyphens: auto;
}}
header.title {{
  text-align: center;
  margin: 6px 0 18px 0;
  padding-bottom: 12px;
  border-bottom: 1px solid #CBD5E1;
}}
header.title h1 {{
  font-size: 16.5pt;
  font-weight: 700;
  line-height: 1.28;
  margin: 0 0 8px 0;
  color: #0F172A;
}}
header.title .author {{
  font-size: 9.8pt;
  color: #334155;
  margin: 0 0 3px 0;
}}
header.title .date {{
  font-size: 9.2pt;
  color: #475569;
  margin: 0;
}}
.abstract {{
  margin: 0 22px 14px 22px;
  font-size: 8.85pt;
  line-height: 1.46;
  color: #1E293B;
}}
.abstract .abs-title {{
  text-align: center;
  font-size: 8.2pt;
  font-weight: 700;
  letter-spacing: 0.14em;
  margin-bottom: 5px;
  color: #0F3D3E;
}}
h2 {{
  font-size: 12pt;
  font-weight: 700;
  color: #0F172A;
  margin: 18px 0 7px 0;
  padding-bottom: 2px;
  border-bottom: 0.75pt solid #CBD5E1;
  break-after: avoid;
}}
h2 .secn {{ margin-right: 4px; }}
p {{ margin: 0 0 6px 0; }}
p.para {{ margin-top: 8px; margin-bottom: 4px; }}
.thm {{
  margin: 10px 0 8px 0;
  padding: 6px 10px;
  border-left: 2.5pt solid #0F3D3E;
  background: #F8FAFC;
  font-style: italic;
  break-inside: avoid;
}}
.thm.defn {{
  font-style: normal;
  border-left-color: #64748B;
  background: #F8FAFC;
}}
.thm-head {{
  font-style: normal;
  font-weight: 700;
  color: #0F172A;
  margin-right: 3px;
}}
.thm em, .thm code, .thm .up {{ font-style: normal; }}
.proof {{
  margin: 6px 0 10px 0;
}}
.prf-head {{
  font-style: italic;
  font-weight: 700;
  margin-right: 4px;
}}
.qed {{
  float: right;
  font-size: 10.5pt;
  line-height: 1.2;
  color: #0F172A;
}}
.proof::after {{ content: ""; display: table; clear: both; }}
.eqrow {{
  display: flex;
  align-items: center;
  margin: 7px 0;
  break-inside: avoid;
}}
.eqrow .eqmath {{ flex: 1; text-align: center; }}
.eqrow .eqtag {{
  width: 34px;
  text-align: right;
  font-size: 9.2pt;
  color: #334155;
}}
.disp {{ margin: 7px 0; break-inside: avoid; text-align: center; }}
.katex-display {{ margin: 0.3em 0 !important; }}
.katex {{ font-size: 1.0em !important; }}
table.aligntbl {{
  width: 100%;
  border-collapse: collapse;
  margin: 7px 0;
  break-inside: avoid;
}}
table.aligntbl td {{
  padding: 2.5px 4px;
  vertical-align: middle;
  border: none;
}}
table.aligntbl td.al-l {{ text-align: right; width: 30%; padding-right: 8px; white-space: nowrap; }}
table.aligntbl td.al-r {{ text-align: left; white-space: nowrap; }}
table.aligntbl td.eqtag {{ text-align: right; width: 38px; font-size: 9.2pt; color: #334155; }}
table.book {{
  width: 100%;
  border-collapse: collapse;
  font-size: 8.6pt;
  margin: 9px 0 10px 0;
  border-top: 1.2pt solid #0F172A;
  border-bottom: 1.2pt solid #0F172A;
  break-inside: avoid;
  text-align: left;
}}
table.book th {{
  font-weight: 700;
  padding: 4.5px 7px;
  border-bottom: 0.7pt solid #334155;
  color: #0F172A;
}}
table.book td {{
  padding: 3.5px 7px;
  vertical-align: top;
}}
ul, ol {{ margin: 4px 0 7px 0; padding-left: 22px; }}
li {{ margin-bottom: 3px; }}
ol.chklist {{ list-style: none; padding-left: 32px; counter-reset: ck; }}
ol.chklist > li {{ counter-increment: ck; position: relative; }}
ol.chklist > li::before {{
  content: "(C" counter(ck) ")";
  font-weight: 700;
  position: absolute;
  left: -32px;
  top: 0;
}}
ol.alphlist {{ list-style-type: lower-alpha; }}
ol.alphlist > li::marker {{ content: "(" counter(list-item, lower-alpha) ") "; }}
ol.numlist {{ list-style-type: decimal; }}
code {{
  font-family: 'Consolas', 'Courier New', monospace;
  font-size: 8.6pt;
  color: #1E293B;
}}
hr.appsep {{
  border: none;
  border-top: 1pt solid #CBD5E1;
  margin: 18px 0 4px 0;
}}
</style>
</head>
<body>
<header class="title">
  <h1>Coalescence of Binary Digital Rivers (OEIS A096303)<br/>by Bit-Length Descent</h1>
  <p class="author">Formalized exposition based on <code>A096303_candidate.tex</code></p>
  <p class="date">19 December 2026</p>
</header>
{body}
</body>
</html>
"""


def main() -> None:
    tex = TEX.read_text(encoding="utf-8")
    out_html = convert_tex_to_html(tex)
    HTML_OUT.write_text(out_html, encoding="utf-8")
    print(f"Wrote {HTML_OUT.name} ({len(out_html):,} bytes)")

    uri = HTML_OUT.resolve().as_uri()
    cmd = [
        str(CHROME),
        "--headless=new",
        "--disable-gpu",
        "--no-pdf-header-footer",
        "--virtual-time-budget=12000",
        f"--print-to-pdf={PDF_OUT}",
        uri,
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
    if res.returncode != 0 or not PDF_OUT.exists():
        raise RuntimeError(f"Chrome failed ({res.returncode}): {res.stderr}")
    print(f"OK  {PDF_OUT.name}  ({PDF_OUT.stat().st_size:,} bytes)")


if __name__ == "__main__":
    main()
