"""Generate the report body, the name checks and the coverage report.

Inputs:  spec.py (examples), entries.py (translations), build/decls.jsonl (from DumpDecls.lean),
         verification.json (results of the last verification run, typeset in Part C).
Outputs: build/body.tex, build/catalogue.tex, build/verification.tex, ../Tests/ReportNames.lean,
         build/coverage.txt. Exits non-zero if a cited name is unknown or a documented theorem
         is not translated.
"""
import json, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import spec, entries

ROOT = os.path.join(HERE, '..')
BUILD = os.path.join(HERE, 'build')
AUTO = re.compile(r'^(eq_\d+|eq_def|proof_\d+|sizeOf_spec|inj|injEq|ofNat_toCtorIdx)$')
MODULE_ORDER = ['Algebra', 'Abstract.Quadratic', 'Abstract.Iteration', 'Abstract.Sums',
    'Abstract.Shift', 'Abstract.Sweep', 'Abstract.Spread', 'Abstract.Relabel', 'Abstract.Residues',
    'Abstract.Digits', 'Abstract.Schedules', 'Abstract.Profile', 'Abstract.Mean',
    'Abstract.Averaging', 'Abstract.Integers', 'Abstract.LogClock', 'Abstract.Radix', 'Protocol.Game', 'Protocol.Network',
    'Protocol.Outcomes', 'Protocol.FFI', 'Protocol.Codec', 'Compat', 'Representations.Numerals',
    'Representations.Columns', 'Representations.Machine', 'Representations.Examples',
    'Applications.Design', 'Applications.Relay', 'Applications.Timetable', 'Applications.System', 'Applications.Parallel', 'Applications.Commons',
    'Applications.Reserve', 'Applications.Sandpile', 'Applications.SandpileRecurrence',
    'Applications.SandpileReturn', 'Applications.SandpileGraph']

decls = [json.loads(l) for l in open(os.path.join(BUILD, 'decls.jsonl'))]
thms = [d for d in decls if d['kind'] == 'thm' and not AUTO.match(d['name'].split('.')[-1])]
by_name = {d['name']: d for d in thms}

def resolve(short):
    full = 'CosmicCovenant.' + short
    if full in by_name:
        return full
    cands = [n for n in by_name if n.endswith('.' + short)]
    if not cands and '.' in short:      # `Module.name`: match by defining module instead
        modpart, last = short.rsplit('.', 1)
        cands = [n for n in by_name if n.split('.')[-1] == last
                 and by_name[n]['module'].endswith('.' + modpart)]
    cands = [n for n in cands if not by_name[n]['module'].endswith('Compat')] or cands
    if len(cands) != 1:
        raise SystemExit(f'cannot resolve {short!r}: {cands}')
    return cands[0]

def rel(full):
    return full[len('CosmicCovenant.'):]

# --- LaTeX helpers -----------------------------------------------------------------------------
SPECIAL = {'\\': r'\textbackslash{}', '{': r'\{', '}': r'\}', '$': r'\$', '&': r'\&', '#': r'\#',
           '^': r'\^{}', '_': r'\_\allowbreak{}', '%': r'\%', '~': r'\~{}'}

def esc(s, breaks=True):
    out = []
    for ch in s:
        if ch in SPECIAL:
            out.append(SPECIAL[ch] if breaks or ch != '_' else r'\_')
        elif ch == '.' and breaks:
            out.append(r'.\allowbreak{}')
        else:
            out.append(ch)
    return ''.join(out)

def md(s):
    """Docstring markdown → LaTeX (code spans in the Lean font, **bold**)."""
    s = ' '.join(s.split())
    parts = re.split(r'(`[^`]*`)', s)
    out = []
    for p in parts:
        if p.startswith('`') and p.endswith('`') and len(p) >= 2:
            out.append(r'{\leanfont ' + esc(p[1:-1]) + '}')
        else:
            t = esc(p, breaks=False)
            t = re.sub(r'\*\*(.+?)\*\*', r'\\textbf{\1}', t)
            out.append(t)
    return ''.join(out)

def lean_name(full):
    return r'\lean{' + esc(rel(full)) + '}'

# --- resolve all entries -------------------------------------------------------------------
cited = {}        # full name -> section id
for sec in entries.SECTIONS:
    for (names, h, m) in sec['entries']:
        for short in names.split():
            cited.setdefault(resolve(short), sec['id'])

# --- coverage ------------------------------------------------------------------------------
documented = [d['name'] for d in thms if d['doc'] and not d['module'].endswith('Compat')
              and not d['module'].endswith('Examples')]
missing = sorted(n for n in documented if n not in cited)
os.makedirs(BUILD, exist_ok=True)
with open(os.path.join(BUILD, 'coverage.txt'), 'w', newline='\n') as f:
    f.write(f'documented theorems: {len(documented)}\ntranslated: {len(documented) - len(missing)}\n')
    for n in missing:
        f.write(f'MISSING {n}\n')

# --- example lookup ------------------------------------------------------------------------
EX = {e['name']: e for e in spec.EXAMPLES}

def example_box(name):
    e = EX[name]
    rows = '\n'.join(f'$\\displaystyle {d}$ & $\\displaystyle {b}$ \\\\[2pt]' for d, b in e['rows'])
    return (f'\\begin{{example}}{{{e["caption"].rstrip(".")}}}\n'
            '\\small\\noindent\\begin{tabularx}{\\linewidth}{@{}>{\\raggedright\\arraybackslash}X>{\\raggedright\\arraybackslash}X@{}}\n'
            '\\textcolor{tenc}{\\textbf{base 10}} & \\textcolor{twoc}{\\textbf{base 2}} \\\\[1pt]\n'
            f'{rows}\n\\end{{tabularx}}\n'
            f'{{\\footnotesize\\color{{muted}} Kernel-checked as \\lean{{{esc("Examples.ex_" + name)}}}.}}\n'
            '\\end{example}\n')

# --- body ----------------------------------------------------------------------------------
body = []
part = None
for sec in entries.SECTIONS:
    if sec['part'] != part:
        part = sec['part']
        title = {'A': 'The translation layer', 'B': 'The library in base 10 and base 2'}[part]
        body.append(f'\\part{{{title}}}\n')
        if part == 'A':
            body.append(r'\input{partA-intro}' + '\n')
        else:
            body.append(r'\input{partB-intro}' + '\n')
    short = sec.get('short') or sec['title'].split(':')[0]
    body.append(f'\\section{{{sec["title"]}}}\\label{{sec:{sec["id"]}}}'
                f'\\markboth{{\\thesection\\quad {short}}}{{}}\n{sec["intro"].strip()}\n')
    for exn in sec['examples']:
        body.append(example_box(exn))
    for (names, h, m) in sec['entries']:
        fulls = [resolve(s) for s in names.split()]
        label = ', '.join(lean_name(f) for f in fulls)
        body.append(f'\\entry{{{label}}}{{{h}}}{{{m}}}\n')
open(os.path.join(BUILD, 'body.tex'), 'w', newline='\n').write('\n'.join(body))

# --- catalogue -----------------------------------------------------------------------------
cat = []
mods = {}
for d in thms:
    mods.setdefault(d['module'][len('CosmicCovenant.'):] if d['module'] != 'CosmicCovenant' else '', []).append(d)
sec_title = {s['id']: s['title'] for s in entries.SECTIONS}
count = 0
for m in MODULE_ORDER:
    ds = sorted(mods.get(m, []), key=lambda d: d['name'])
    if not ds:
        continue
    cat.append(f'\\subsection*{{\\lean{{{esc(m)}}}}}\\addcontentsline{{toc}}{{subsection}}{{{esc(m, breaks=False)}}}\n')
    for d in ds:
        count += 1
        where = (f'\\S\\ref{{sec:{cited[d["name"]]}}}' if d['name'] in cited
                 else ('example' if m.endswith('Examples') else
                       ('deprecated alias' if m == 'Compat' else 'supporting lemma')))
        doc = md(d['doc']) if d['doc'] else ''
        stmt = esc(' '.join(d['type'].split()).replace('CosmicCovenant.', ''))
        cat.append(f'\\catitem{{{esc(rel(d["name"]))}}}{{{where}}}{{{doc}}}{{{stmt}}}\n')
open(os.path.join(BUILD, 'catalogue.tex'), 'w', newline='\n').write(''.join(cat))
unlisted = set(d['module'] for d in thms) - {'CosmicCovenant.' + m for m in MODULE_ORDER}
if unlisted:
    raise SystemExit(f'modules missing from MODULE_ORDER: {unlisted}')

# --- Lean name checks ----------------------------------------------------------------------
names_lean = ['-- GENERATED by report/gen.py — do not edit by hand.', 'import CosmicCovenant', '',
              '/-! Every theorem cited in the report exists under the cited name. -/', '']
for full in sorted(cited):
    names_lean.append(f'#check @{full}')
for e in spec.EXAMPLES:
    names_lean.append(f'#check @CosmicCovenant.Examples.ex_{e["name"]}')
open(os.path.join(ROOT, 'Tests', 'ReportNames.lean'), 'w', newline='\n').write('\n'.join(names_lean) + '\n')

# --- statistics for the report ---------------------------------------------------------------
stats = dict(theorems=len(thms), catalogued=count, documented=len(documented), cited=len(cited),
             missing=len(missing), examples=len(spec.EXAMPLES),
             numerals=len(set((b, tuple(d), n) for b, d, n in spec.NUMERALS)),
             entries=sum(len(s['entries']) for s in entries.SECTIONS), sections=len(entries.SECTIONS))
json.dump(stats, open(os.path.join(BUILD, 'stats.json'), 'w', newline='\n'), indent=1)
ver_path = os.path.join(HERE, 'verification.json')
ver = json.load(open(ver_path)) if os.path.exists(ver_path) else {}
macros = {**{k: str(v) for k, v in stats.items()}, **{k: str(v) for k, v in ver.items()}}
with open(os.path.join(BUILD, 'stats.tex'), 'w', newline='\n') as f:
    for k, v in macros.items():
        cs = 'stat' + ''.join(w.capitalize() for w in re.split(r'[_\W]+', k) if w)
        cs = re.sub(r'\d', lambda m: 'ABCDEFGHIJ'[int(m.group())], cs)
        f.write(f'\\newcommand{{\\{cs}}}{{{esc(v, breaks=False)}}}\n')
print(json.dumps(stats))
if missing:
    print('MISSING translations:', *missing, sep='\n  ')
    sys.exit(1)
