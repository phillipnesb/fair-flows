#!/usr/bin/env python3
"""Check the Cosmic Covenant bundle.

    python3 verify.py                 # standard tier: Python tests, the C self-test, Lean
    python3 verify.py --tier quick    # Python only, about a minute; Lean does not run
    python3 verify.py --tier full     # also difftest, more proof checkers, the PDFs and CBMC
    python3 verify.py --strict        # count a skipped step as a failure
    python3 verify.py --list          # what each step checks and what it needs

Every step ends as PASS, FAIL or SKIP. A step is skipped, with the reason, if something it needs
is missing. The last line is the verdict:

  VERIFIED      exit status 0. No step failed, and the lake-build step passed: Lean checked every
                proof of the library on this machine, and the axiom audit passed. Steps that were
                skipped are named.
  NOT VERIFIED  exit status 3. No step failed, but the lake-build step did not run: Lean is
                missing, or the step was not chosen. The quick tier can end no better than this.
  FAILED        exit status 1. A step failed or, with --strict, was skipped.

So `python3 verify.py --strict` exits with 0 only if every step of its tier ran and passed.
Exit status 2 means that the command line was wrong and nothing ran.

Python 3.8 or later is enough to start, without further packages. The steps run in a temporary
copy; the only file written here is the record, verify-report.json. Tools are taken from the PATH
unless one of these environment variables names them:

  CC                a 64-bit GCC or Clang
  LEAN, LAKE        the programs of Lean (elan's, in ~/.elan/bin, are found without this)
  LEAN4CHECKER      lean4checker, built with the Lean version that `lake` runs here
  LEAN_NEW          the folder of a Lean 4.36.0 or later, for the step other-checkers (else the
                    lowest such version found on the PATH or in elan's folder)
  COMPARATOR_BWRAP  bubblewrap
  CBMC              CBMC 6 or later
  NODE              Node.js
"""
import argparse, contextlib, glob, hashlib, json, os, platform, re, shutil, subprocess, sys
import tempfile, time

ROOT = os.path.dirname(os.path.abspath(__file__))
TIERS = ['quick', 'standard', 'full']
AXIOMS = {'propext', 'Quot.sound'}      # the only axioms the library may use


class Skip(Exception):
    """The step cannot run here. The message says what is missing."""


class Fail(Exception):
    """A check did not pass."""


def run(cmd, cwd, timeout=3600, env=None, stdout=None):
    """Exit status and output of a command. If `stdout` is an open file, it takes the standard
    output, and only the error output is returned."""
    e = dict(os.environ)
    e['PYTHONUTF8'] = '1'          # UTF-8 files and output on every OS (Windows defaults differ)
    if env:
        e.update(env)
    p = subprocess.run(cmd, cwd=cwd, stdout=stdout or subprocess.PIPE,
                       stderr=subprocess.PIPE if stdout else subprocess.STDOUT,
                       timeout=timeout, env=e)
    return p.returncode, (p.stderr if stdout else p.stdout).decode('utf-8', 'replace')


def which(*names, env_var=None, extra_dirs=()):
    """Path of the program that the environment variable names, else of the first of these
    programs that is there, else None. A variable that names no program skips the step."""
    if env_var and os.environ.get(env_var):
        w = shutil.which(os.environ[env_var])
        if not w:
            raise Skip(f'{env_var} is set to {os.environ[env_var]}, which is not a program here')
        return os.path.abspath(w)
    for n in names:
        w = shutil.which(n)
        if w:
            return w
        for d in extra_dirs:
            c = os.path.join(os.path.expanduser(d), n)
            if os.path.isfile(c) and os.access(c, os.X_OK):
                return c
    return None


def tail(out, n=12):
    return '\n'.join(out.strip().splitlines()[-n:])


# --------------------------------------------------------------------------------------------
# Steps
# --------------------------------------------------------------------------------------------
def step_manifest(ctx):
    path = os.path.join(ROOT, 'MANIFEST.sha256')
    if not os.path.exists(path):
        raise Fail('MANIFEST.sha256 is missing')
    bad, n = [], 0
    for line in open(path, encoding='utf-8'):
        line = line.rstrip('\n')
        if not line:
            continue
        digest, rel = line.split('  ', 1)
        n += 1
        f = os.path.join(ROOT, *rel.split('/'))
        if not os.path.exists(f):
            bad.append(f'missing {rel}')
            continue
        h = hashlib.sha256(open(f, 'rb').read()).hexdigest()
        if h != digest:
            bad.append(f'changed {rel}')
    if bad:
        raise Fail(f'{len(bad)} of {n} files differ: ' + '; '.join(bad[:5]))
    return f'{n} files match their SHA-256 digests'


def step_generated(ctx):
    code, out = run([sys.executable, 'report/gen_lean.py'], ctx.work)
    if code:
        raise Fail(tail(out))
    for rel in ['CosmicCovenant/Representations/Examples.lean', 'Tests/ReportNumerals.lean']:
        a = open(os.path.join(ROOT, rel), 'rb').read()
        b = open(os.path.join(ctx.work, rel), 'rb').read()
        if a != b:
            raise Fail(f'{rel} does not regenerate identically from report/spec.py')
    code, out = run([sys.executable, 'scripts/amalgamate.py'], ctx.work)
    with open(os.path.join(ROOT, 'CosmicCovenant_all.lean'), encoding='utf-8', newline='') as f:
        if code or out.replace('\r\n', '\n') != f.read():
            raise Fail('CosmicCovenant_all.lean is not what scripts/amalgamate.py makes of the '
                       'sources: run scripts/refresh.sh')
    code, out = run([sys.executable, 'scripts/agents.py', '--check'], ctx.work)
    if code:
        raise Fail(tail(out))
    art = json.load(open(os.path.join(ROOT, 'artifact.json'), encoding='utf-8'))
    written = count_written_theorems(ROOT)
    if art['expected_results']['theorems_written'] != written:
        raise Fail(f"artifact.json says {art['expected_results']['theorems_written']} written "
                   f'theorems; the Lean sources hold {written}')
    return ('Lean examples and numeral checks regenerate byte-for-byte from report/spec.py; the '
            'single file matches the sources; llms.txt and agents.json match artifact.json; '
            f'{written} written theorems counted')


def files_below(root, folder, ending):
    """The files below a folder of `root` whose names end like this, relative to `root`."""
    return sorted(os.path.relpath(os.path.join(d, f), root)
                  for d, _, files in os.walk(os.path.join(root, folder))
                  for f in files if f.endswith(ending))


def count_written_theorems(root):
    """Lines under CosmicCovenant/ that begin with `theorem` or `private theorem`, comments left out."""
    n = 0
    for path in files_below(root, 'CosmicCovenant', '.lean'):
        with open(os.path.join(root, path), encoding='utf-8') as f:
            depth, code = 0, []
            for part in re.split(r'(/-|-/|--[^\n]*)', f.read()):
                if part == '/-':
                    depth += 1
                elif part == '-/':
                    depth = max(depth - 1, 0)
                elif depth and part.startswith('--') and part.endswith('-/'):
                    depth -= 1      # a comment that closes with `--/` or `-- … -/`
                elif not depth and not part.startswith('--'):
                    code.append(part)
            n += len(re.findall(r'^(?:private )?theorem ', ''.join(code), re.M))
    return n


def step_sandpile(ctx):
    code, out = run([sys.executable, 'sandpile/tests.py'], ctx.work, timeout=1800)
    if code:
        raise Fail(tail(out))
    code2, out2 = run([sys.executable, 'sandpile/tests.py', '--break'], ctx.work, timeout=1800)
    caught = out2.count('broken rule caught')
    if code2 or not caught:
        raise Fail('a rule broken on purpose was not caught: ' + tail(out2))
    return f'{tail(out, 1)}; {caught} rules broken on purpose, one at a time, and each is caught'


def step_coverage(ctx):
    code, out = run([sys.executable, 'report/gen.py'], ctx.work)
    m = re.search(r'\{.*"missing".*\}', out)
    if code or not m:
        raise Fail(tail(out))
    st = json.loads(m.group(0))
    a = open(os.path.join(ROOT, 'Tests/ReportNames.lean'), 'rb').read()
    b = open(os.path.join(ctx.work, 'Tests/ReportNames.lean'), 'rb').read()
    if a != b:
        raise Fail('Tests/ReportNames.lean does not regenerate identically')
    return (f"{st['documented']} documented theorems, {st['missing']} untranslated; "
            f"{st['cited']} cited names resolve; {st['catalogued']} theorems catalogued")


def step_simulations(ctx):
    rec = json.load(open(os.path.join(ROOT, 'sim', 'results.json')))
    code, out = run([sys.executable, 'sim/simulate.py'], ctx.work, timeout=1800)
    if code:
        raise Fail(tail(out))
    new = json.load(open(os.path.join(ctx.work, 'sim', 'results.json')))
    for k in ['s1', 's1_violations', 's2', 's2_violations', 's4', 's5', 's6', 's7', 's8']:
        if new[k] != rec[k]:
            raise Fail(f'simulation {k} differs from the recorded results')
    note = ''
    if new['s3'] is None:
        note = '; floating-point comparison S3 skipped (NumPy not installed)'
    else:
        ints = [d for _, d in new['s3']['integer']]
        if any(ints) or new['s3']['float64'][-1][1] > 1e-12 or new['s3']['float32'][-1][1] > 1e-6:
            raise Fail('floating-point comparison S3 out of the recorded range')
    return (f"{len(new['s1']) + len(new['s2'])} runs, {new['s1_violations'] + new['s2_violations']} "
            f"violations of proved formulas; deterministic results match the record{note}")


def step_relay(ctx):
    rec = json.load(open(os.path.join(ROOT, 'sim', 'relay_results.json')))
    code, out = run([sys.executable, 'sim/relay_sim.py'], ctx.work, timeout=1800)
    if code:
        raise Fail(tail(out))
    new = json.load(open(os.path.join(ctx.work, 'sim', 'relay_results.json')))
    if new != rec:
        raise Fail('relay simulation differs from the recorded results')
    v = sum(r['violations'] for r in new['rows'])
    if v:
        raise Fail(f'{v} violations of proved rules')
    return (f"{sum(r['messages'] for r in new['rows'])} messages, "
            f"{sum(r['carried'] for r in new['rows'])} of them carried, 0 violations of proved "
            'rules; results match the record')


def step_kernel(ctx):
    code, out = run([sys.executable, 'system/tests.py', 'kernel'], ctx.work, timeout=1800)
    if code:
        raise Fail(tail(out))
    return tail(out, 1)


def step_messaging(ctx):
    code, out = run([sys.executable, 'system/tests.py'], ctx.work, timeout=1800)
    if code == 3:
        raise Skip('needs the Python package `cryptography` (pip install cryptography)')
    if code:
        raise Fail(tail(out))
    return tail(out, 1)


def step_commons(ctx):
    code, out = run([sys.executable, 'commons/tests.py', 'core'], ctx.work, timeout=1800)
    if code:
        raise Fail(tail(out))
    return tail(out, 1)


def step_claims(ctx):
    code, out = run([sys.executable, 'commons/tests.py'], ctx.work, timeout=1800)
    if code == 3:
        raise Skip('needs the Python package `cryptography` (pip install cryptography)')
    if code:
        raise Fail(tail(out))
    return tail(out, 1)


def step_phone_page(ctx):
    js = open(os.path.join(ROOT, 'phone', 'checks.js'), encoding='utf-8').read()
    core = js.replace("if(typeof module!=='undefined')module.exports={runChecks,fairShares};", '')
    page = open(os.path.join(ROOT, 'phone', 'covenant-pocket-witness.html'), encoding='utf-8').read()
    if core not in page:
        raise Fail('phone page does not embed the current phone/checks.js')
    for f in ('LICENSE', 'PLEDGE.md'):
        if not os.path.exists(os.path.join(ROOT, f)):
            raise Fail(f'{f} is missing')
    return 'phone page embeds the current checks; LICENSE and PLEDGE.md present'


def step_phone_checks(ctx):
    node = which('node', env_var='NODE')
    if not node:
        raise Skip('needs Node.js (or open phone/covenant-pocket-witness.html in any browser)')
    code, out = run([node, '-e', "const r=require('./phone/checks.js').runChecks();"
                     "const h=require('crypto').createHash('sha256').update(r.text).digest('hex');"
                     "console.log(r.total+' '+r.failed+' '+h)"], ctx.work)
    if code:
        raise Fail(tail(out))
    total, failed, digest = out.split()
    page = open(os.path.join(ROOT, 'phone', 'covenant-pocket-witness.html'), encoding='utf-8').read()
    if failed != '0' or digest not in page:
        raise Fail(f'{failed} failed cases, or fingerprint {digest} is not the one in the page')
    return f'{total} cases, 0 failed; report fingerprint matches the page'


def step_guide(ctx):
    code, out = run([sys.executable, 'guide/checks.py'], ctx.work, timeout=1800)
    if code:
        raise Fail(tail(out))
    return tail(out, 1)


# An error for the C checks to find: half an odd gap is rounded up when both holdings are large.
HALF_GAP = '? (df - rf) / 2 : 0;'
PLANTED = '? (df - rf + (rf >> 33 && df < SIZE_MAX - 100)) / 2 : 0;'
CAUGHT = 'a rounding error planted in a copy of the C code is caught'


@contextlib.contextmanager
def planted_error(ctx):
    """Put the error into the working copy of c/ccp.c, and take it out again."""
    path = os.path.join(ctx.work, 'c', 'ccp.c')
    with open(path, encoding='utf-8', newline='') as f:
        good = f.read()
    if good.count(HALF_GAP) != 1:
        raise Fail('half_gap in c/ccp.c has changed: change HALF_GAP and PLANTED in verify.py too')
    try:
        with open(path, 'w', encoding='utf-8', newline='') as f:
            f.write(good.replace(HALF_GAP, PLANTED))
        yield
    finally:
        with open(path, 'w', encoding='utf-8', newline='') as f:
            f.write(good)


def step_c(ctx):
    cc = which('cc', 'gcc', 'clang', env_var='CC')
    if not cc:
        raise Skip('no C compiler (set CC, or install gcc or clang)')
    exe = os.path.join(ctx.work, 'selftest' + ('.exe' if os.name == 'nt' else ''))
    probe = os.path.join(ctx.work, 'probe.c')
    with open(probe, 'w') as f:
        f.write('typedef char bits64[sizeof(__SIZE_TYPE__) == 8 ? 1 : -1];\n'
                'int main(void) { return (int)sizeof(unsigned __int128) - 16; }\n')
    code, out = run([cc, '-o', exe, probe], ctx.work)
    if code:
        raise Skip(f'{cc} is not a 64-bit GCC or Clang that works here: ' + tail(out, 3))

    def selftest():
        code, out = run([cc, '-O2', '-o', exe, 'c/selftest.c', 'c/ccp.c'], ctx.work)
        if code:
            raise Fail(tail(out))
        return run([exe], ctx.work, timeout=1800)
    code, out = selftest()
    if code or ' 0 mismatches' not in out:
        raise Fail(tail(out))
    with planted_error(ctx):
        if selftest()[0] != 1:
            raise Fail('the self-test did not find a rounding error planted in c/ccp.c')
    return f'{out.strip()} ({os.path.basename(cc)}); {CAUGHT}'


def lean_program(ctx, name):
    """Path of `lean` or `lake`, and its version line. It has to run: elan may have no toolchain."""
    path = which(name, env_var=name.upper(), extra_dirs=['~/.elan/bin'])
    if not path:
        raise Skip(f'no {name} (install elan: https://github.com/leanprover/elan)')
    code, out = run([path, '--version'], ctx.work, timeout=1800)
    if code:
        raise Skip(f'{path} does not run: ' + tail(out, 3))
    return path, out.strip()


def built_lake(ctx):
    """Path of `lake`, once the lake-build step has passed."""
    if not getattr(ctx, 'lake', None):
        raise Skip('needs the lake-build step to pass in the same run')
    return ctx.lake


def step_lean_single(ctx):
    lean, version = lean_program(ctx, 'lean')
    code, out = run([lean, 'CosmicCovenant_all.lean'], ctx.work, timeout=3600)
    if code or out.strip():
        raise Fail(tail(out))
    return f'checked by {version}; no error and no warning'


def unseen_by_the_audit(root, paths):
    """Lines that use native evaluation or switch the kernel off. An `example` leaves nothing
    behind in a compiled module, so this looks at the text, comments left out."""
    places = []
    for path in paths:
        with open(os.path.join(root, path), encoding='utf-8') as f:
            code = re.sub(r'/-.*?-/|--[^\n]*', lambda m: '\n' * m[0].count('\n'), f.read(),
                          flags=re.S)
        places += [f'{path}:{n}' for n, line in enumerate(code.split('\n'), 1)
                   if re.search(r'native_decide|\+native|ofReduceBool|skipKernelTC', line)]
    return places


def step_lake(ctx):
    lake, version = lean_program(ctx, 'lake')
    lean = re.search(r'Lean version [^\s,)]+', version)
    modules = [m for f in ('CosmicCovenant', 'Tests') for m in files_below(ctx.work, f, '.lean')]
    # The audit itself is left out: it may have to name what it refuses.
    places = unseen_by_the_audit(ctx.work, [m for m in modules if not m.endswith('Audit.lean')])
    if places:
        raise Fail('native evaluation, or the kernel switched off: ' + ', '.join(places))
    code, out = run([lake, 'build'], ctx.work, timeout=7200)
    # The line that Tests/Audit.lean prints: "audited declarations: N theorems, M definitions",
    # which may go on with the number of examples and what the numbers include.
    m = re.search(r'audited declarations: ([1-9]\d* theorems, .+)', out)
    if code or 'error' in out.lower() or not m:
        errors = [line for line in out.splitlines() if 'error' in line.lower()]
        raise Fail('\n'.join(errors[:12]) or tail(out))
    warnings = [line for line in out.splitlines() if 'warning' in line]
    if warnings:
        raise Fail(f'warnings: {len(warnings)}\n' + '\n'.join(warnings[:12]))
    built = files_below(ctx.work, os.path.join('.lake', 'build', 'lib'), '.olean')
    unbuilt = [p for p in modules
               if not any(b.endswith(os.sep + p[:-len('lean')] + 'olean') for b in built)]
    if unbuilt:
        raise Fail('not imported, so not checked: ' + ', '.join(unbuilt))
    ctx.lake = lake
    return (f'{len(modules)} modules build with 0 warnings ({lean.group(0) if lean else version}); '
            'the axiom audit, which allows only propext and Quot.sound, passes: '
            + m.group(1).strip())


def step_difftest(ctx):
    lake = built_lake(ctx)
    exe = os.path.join(ctx.work, '.lake', 'build', 'bin', 'difftest')
    exe += '.exe' if os.name == 'nt' else ''

    def difftest(cwd):
        if os.path.exists(exe):
            os.remove(exe)                          # Lake does not notice a change in c/ccp.c
        code, out = run([lake, 'build', 'difftest'], ctx.work, timeout=3600)
        if code and re.search(r'(ccp\.c|DiffTest\.lean):\d+:\d+', out):
            raise Fail(tail(out))                   # an error in one of the two files
        if code:
            raise Skip('difftest does not link (needs a C toolchain that Lean can use): '
                       + tail(out, 5))
        return run([exe], cwd, timeout=3600)
    code, out = difftest(ctx.work)
    if code or 'mismatches: 0' not in out:
        raise Fail(tail(out))
    with planted_error(ctx):
        # Run elsewhere: next to a changed c/ccp.c the program would stop at once and say so.
        if difftest(os.path.dirname(ctx.work))[0] != 1:
            raise Fail('difftest did not find a rounding error planted in c/ccp.c')
    return f'{tail(out, 1)}; {CAUGHT}'


def step_lean4checker(ctx):
    checker = which('lean4checker', env_var='LEAN4CHECKER')
    if not checker:
        raise Skip('no lean4checker (set LEAN4CHECKER to one built with the Lean version used '
                   'here)')
    lake = built_lake(ctx)
    for mod in ['CosmicCovenant', 'Tests']:
        code, out = run([lake, 'env', checker, mod], ctx.work, timeout=7200)
        if 'incompatible header' in out:
            raise Skip(f'{checker} was built with another Lean version: ' + tail(out, 2))
        if code:
            raise Fail(tail(out))
    return "every declaration of the library and its tests passed Lean's own kernel a second time"


def new_lean():
    """(version, folder of its programs) of a Lean 4.36.0 or later: the one in LEAN_NEW, else the
    lowest among the Lean on the PATH and those elan has installed. Nothing is downloaded."""
    home = os.environ.get('LEAN_NEW')
    if home:
        folders = [os.path.join(os.path.abspath(home), 'bin'), os.path.abspath(home)]
    else:
        elan = os.environ.get('ELAN_HOME') or os.path.expanduser('~/.elan')
        folders = glob.glob(os.path.join(elan, 'toolchains', '*', 'bin'))
        usual = which('lake', env_var='LAKE')
        # Not elan's own `lake`: it stands for the version in lean-toolchain, and would fetch it.
        if usual and os.path.realpath(os.path.dirname(usual)) != os.path.realpath(
                os.path.join(elan, 'bin')):
            folders.append(os.path.dirname(usual))
    found = []
    for folder in folders:
        lake = shutil.which('lake', path=folder)
        out = run([lake, '--version'], ROOT)[1] if lake else ''
        m = re.search(r'\(Lean version (\d+)\.(\d+)\.(\d+)\)', out)
        if m and tuple(map(int, m.groups())) >= (4, 36, 0):
            found.append((tuple(map(int, m.groups())), folder))
    if not found:
        raise Skip(f'no Lean 4.36.0 or later in {home} (LEAN_NEW)' if home else
                   'no Lean 4.36.0 or later (set LEAN_NEW to its folder, or install it with elan)')
    return min(found)


def step_other_checkers(ctx):
    """Give an export of the library to every checker that a newer Lean brings along (`lake check
    --paranoid`): Lean's kernel, leanchecker-paranoid, con-leche and con-ron, by the makers of Lean,
    and lean4lean and nanoda, by other authors. The export holds every declaration of the library
    that report/DumpDecls.lean lists, which leaves out private and generated names, and all that
    these use. So a private or generated theorem that nothing listed uses is not in it."""
    version, programs = new_lean()
    bwrap = which('bwrap', env_var='COMPARATOR_BWRAP')
    if not bwrap:
        raise Skip('needs bubblewrap (bwrap): `lake check` runs the checkers in a sandbox')
    code, out = run([bwrap, '--ro-bind', '/', '/', '--unshare-all', '--', 'true'], ctx.work)
    if code:
        raise Skip('bubblewrap cannot make a sandbox here: ' + tail(out, 1))
    name = '.'.join(map(str, version))
    copy = os.path.join(os.path.dirname(ctx.work), 'lean-' + name)
    shutil.copytree(ROOT, copy, ignore=ignore)
    with open(os.path.join(copy, 'lean-toolchain'), 'w') as f:
        f.write(f'leanprover/lean4:v{name}\n')
    lake = os.path.join(programs, 'lake')
    env = {'PATH': programs + os.pathsep + os.environ.get('PATH', ''), 'LEAN_ABORT_ON_PANIC': '1'}
    code, out = run([lake, 'build', 'CosmicCovenant'], copy, timeout=7200, env=env)
    if code:
        # The library is tested with 4.36.0; that a later version refuses it says nothing here.
        raise (Fail if version == (4, 36, 0) else Skip)(f'no build with Lean {name}: ' + tail(out))
    code, out = run([lake, 'env', 'lean', 'report/DumpDecls.lean'], copy, env=env)
    if code:
        raise Fail(tail(out))
    with open(os.path.join(copy, 'report', 'build', 'decls.jsonl'), encoding='utf-8') as f:
        listed = [json.loads(line) for line in f]
    theorems = sum(d['kind'] == 'thm' for d in listed)
    if not theorems:
        raise Fail('report/DumpDecls.lean lists no theorem')
    export = os.path.join(copy, 'library.ndjson')
    with open(export, 'wb') as f:
        code, out = run([lake, 'env', 'leanexport', 'CosmicCovenant', '--']
                        + [d['name'] for d in listed], copy, env=env, stdout=f)
    if code or out:
        raise Fail('leanexport: ' + tail(out))
    code, out = run([lake, 'check', '--from-export', export, '--paranoid'], copy, timeout=7200,
                    env=env)
    if code == 2:
        raise Skip('`lake check` could not start: ' + tail(out, 3))
    accepted = re.findall(r'^(.+) kernel accepts the solution$', out, re.M)
    rejected = re.findall(r'^(.+) kernel rejected the solution$', out, re.M)
    if code or rejected or not {'lean4lean', 'nanoda'} <= set(accepted):
        raise Fail(f'accepted by: {", ".join(accepted) or "none"}; rejected by: '
                   f'{", ".join(rejected) or "none"}\n' + tail(out, 30))
    # `lake check` permits Classical.choice; this library does not use it.
    axioms = re.search(r'^Uses axioms: (.+)$', out, re.M)
    if not axioms or not set(axioms.group(1).split(', ')) <= AXIOMS:
        raise Fail('an axiom other than propext and Quot.sound: ' + tail(out, 1))
    return (f'{theorems} theorems, {len(listed) - theorems} definitions and types, and all they '
            f'use, exported with Lean {name}, are accepted by {len(accepted)} checkers '
            f'({", ".join(accepted)}); axioms: {axioms.group(1)}')


def step_pdfs(ctx):
    lake = built_lake(ctx)
    bash, python = which('bash'), which('python3')
    missing = [n for n in ('bash', 'python3', 'xelatex') if not which(n)]
    if python and run([python, '-c', 'import matplotlib'], ctx.work)[0]:
        missing.append(f'matplotlib for {python} (guide/figures.py draws with it)')
    if missing:
        raise Skip('needs ' + ', '.join(missing))
    env = {'PATH': os.path.dirname(lake) + os.pathsep + os.environ.get('PATH', '')}
    for part in ['report', 'guide']:
        code, out = run([bash, f'scripts/{part}.sh'], ctx.work, timeout=3600, env=env)
        log = ''
        path = os.path.join(ctx.work, part, 'build', 'main.log')
        if os.path.exists(path):
            with open(path, encoding='utf-8', errors='replace') as f:
                log = f.read()
        if code:
            m = re.search(r"File `[^']+' not found|The font \S+ cannot be\s+found", log)
            raise Skip(f'TeX lacks something for the {part}: {m.group(0)}') if m else Fail(
                f'scripts/{part}.sh: ' + tail(out))
        if re.search('Overfull|undefined', log):
            raise Fail(f'layout warnings in {part}/build/main.log')
    return 'report and guide rebuilt; no overfull boxes or undefined references in either log'


def step_cbmc(ctx):
    bash, cbmc = which('bash'), which('cbmc', env_var='CBMC')
    if not (bash and cbmc):
        raise Skip('needs bash and CBMC 6 or later (set CBMC)')
    version = run([cbmc, '--version'], ctx.work)[1].strip()
    if not re.match(r'\d+\.', version) or int(version.split('.')[0]) < 6:
        raise Skip(f'needs CBMC 6 or later; {cbmc} is {version}')
    script = [bash, 'scripts/cbmc.sh']
    code, out = run(script, ctx.work, timeout=7200, env={'CBMC': cbmc})
    counts = [int(n) for n in re.findall(r'\*\* 0 of (\d+) failed', out)]
    if code or len(counts) != 4 or out.count('VERIFICATION SUCCESSFUL') != 4:
        raise Fail(tail(out))
    with planted_error(ctx):
        if 'VERIFICATION FAILED' not in run(script, ctx.work, timeout=7200, env={'CBMC': cbmc})[1]:
            raise Fail('CBMC did not find a rounding error planted in c/ccp.c')
    return ('c/ccp.c equals c/ccp_spec.h, a C copy of the Lean definitions made by hand, for all '
            f'64-bit inputs ({sum(counts)} properties, each of them reached); {CAUGHT}')


# (name, tier, what it checks, what it needs, function)
STEPS = [
    ('integrity', 'quick', 'Every file listed in MANIFEST.sha256 has its listed digest',
     'Python', step_manifest),
    ('report-sources', 'quick', 'Generated Lean files, the single file, llms.txt and agents.json '
     'match their sources', 'Python', step_generated),
    ('coverage', 'quick', 'Every documented theorem has a translation; every name the report cites '
     'exists (in the committed list report/build/decls.jsonl)', 'Python', step_coverage),
    ('simulations', 'quick', 'Simulations: 0 violations, deterministic results reproduce',
     'Python (NumPy optional)', step_simulations),
    ('relay-simulation', 'quick', 'Relay simulation: every carried message keeps the proved '
     'rules, results reproduce', 'Python', step_relay),
    ('system-kernel', 'quick', 'Kernel: same log on every run, credits conserved, fair shares, '
     'tokens checked', 'Python', step_kernel),
    ('commons', 'quick', 'Commons toolkit: fair shares, pool, lossy microgrid, steward',
     'Python', step_commons),
    ('phone-page', 'quick', 'Phone page contains the current phone/checks.js; licence and pledge '
     'present', 'Python', step_phone_page),
    ('guide-numbers', 'quick', 'Numbers and exercise answers of the guide, recomputed',
     'Python', step_guide),
    ('sandpile', 'quick', 'Sandpile mirror: Part X theorems on random cases; recurrent piles and '
     'their number up to 3 x 3', 'Python', step_sandpile),
    ('system-messaging', 'standard', 'Messenger and witness: encryption, Kind Delivery, attacks '
     'detected', 'Python + cryptography', step_messaging),
    ('commons-claims', 'standard', 'Signed measurement claims: same verdicts for the same valid '
     'claims', 'Python + cryptography', step_claims),
    ('phone-checks', 'standard', 'The phone page checks pass and reproduce their fingerprint',
     'Node.js', step_phone_checks),
    ('c-selftest', 'standard', 'c/ccp.c agrees with c/ccp_spec.h, a C copy of the Lean definitions '
     'made by hand, on 11.2 million cases', '64-bit GCC or Clang', step_c),
    ('lean-single-file', 'standard', 'Lean checks the library and its tests as one file, without '
     'the axiom audit', 'lean (elan)', step_lean_single),
    ('lake-build', 'standard', 'Lean checks every module of the library and tests; the axiom audit '
     'passes. No VERIFIED without this step', 'lake (elan)', step_lake),
    ('difftest', 'full', 'Compiled c/ccp.c agrees with the Lean definitions themselves on 10.4 '
     'million cases', 'lake-build + a C toolchain', step_difftest),
    ('lean4checker', 'full', "Every declaration goes through Lean's own kernel a second time",
     'lake-build + lean4checker', step_lean4checker),
    ('other-checkers', 'full', 'The checkers that come with a newer Lean accept every public '
     'theorem and definition of the library, with all they use; two of them, lean4lean and nanoda, '
     'are not by the makers of Lean',
     'Lean 4.36.0 or later (LEAN_NEW or elan) + bubblewrap', step_other_checkers),
    ('pdfs', 'full', 'The PDFs of the report and the guide build without layout warnings',
     'lake-build + bash, xelatex, matplotlib', step_pdfs),
    ('cbmc', 'full', 'c/ccp.c equals c/ccp_spec.h, a C copy of the Lean definitions made by hand, '
     'for all 64-bit inputs', 'bash + CBMC 6', step_cbmc),
]


def judge(results, strict):
    """(verdict, exit status, reason), as the help at the top of this file describes them."""
    steps = {s: [r['step'] for r in results if r['status'] == s] for s in ('PASS', 'SKIP', 'FAIL')}
    skipped = 'skipped: ' + ', '.join(steps['SKIP'])
    if steps['FAIL']:
        return 'FAILED', 1, ', '.join(steps['FAIL'])
    if strict and steps['SKIP']:
        return 'FAILED', 1, f'with --strict every step has to run; {skipped}'
    if 'lake-build' not in steps['PASS']:
        return 'NOT VERIFIED', 3, (
            'no step failed, but the lake-build step, where Lean checks every proof and the axiom '
            'audit runs, was ' + ('skipped' if 'lake-build' in steps['SKIP'] else 'not chosen'))
    return 'VERIFIED', 0, ('Lean checked every proof of the library here, and no step failed'
                           + (f'; {skipped}' if steps['SKIP'] else ''))


class Ctx:
    pass


def ignore(_dir, names):
    return [n for n in names if n in ('.git', '.lake', '__pycache__', 'verify-report.json')]


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--tier', choices=TIERS, default='standard',
                    help='how many steps to run (default: standard); see --list')
    ap.add_argument('--only', help='comma-separated step names to run')
    ap.add_argument('--strict', action='store_true', help='count a skipped step as a failure')
    ap.add_argument('--keep', action='store_true', help='keep the temporary working copy')
    ap.add_argument('--json', default=os.path.join(ROOT, 'verify-report.json'),
                    help='where to write the record')
    ap.add_argument('--list', action='store_true', help='list the steps and what each needs')
    a = ap.parse_args()
    if a.list:
        for name, tier, what, needs, _ in STEPS:
            print(f'{name:17} {tier:9} {what}  [needs: {needs}]')
        return 0
    if hasattr(sys.stdout, 'reconfigure'):
        sys.stdout.reconfigure(errors='replace')
    if sys.version_info < (3, 8):
        print('Python 3.8 or newer is required.')
        return 1
    chosen = [s for s in STEPS if TIERS.index(s[1]) <= TIERS.index(a.tier)]
    if a.only:
        names = a.only.split(',')
        unknown = [n for n in names if n not in [s[0] for s in STEPS]]
        if unknown:
            ap.error('no such step: ' + ', '.join(unknown) + ' (see --list)')
        chosen = [s for s in STEPS if s[0] in names]
    with open(os.path.join(ROOT, 'artifact.json'), encoding='utf-8') as f:
        version = json.load(f)['version']
    started = time.strftime('%Y-%m-%dT%H:%M:%S%z')
    ctx = Ctx()
    ctx.work = os.path.join(tempfile.mkdtemp(prefix='cosmic-covenant-'), 'bundle')
    shutil.copytree(ROOT, ctx.work, ignore=ignore)
    print(f"Cosmic Covenant {version} - {'chosen steps' if a.only else a.tier + ' tier'} on "
          f'{platform.platform()}, Python {platform.python_version()}')
    print(f'working copy: {ctx.work}\n')
    results = []
    for name, tier, what, needs, fn in chosen:
        t0 = time.time()
        tty = sys.stdout.isatty()
        if tty:
            print(f'  {name:18} ...', end='', flush=True)
        try:
            detail, status = fn(ctx), 'PASS'
        except Skip as e:
            detail, status = str(e), 'SKIP'
        except Fail as e:
            detail, status = str(e), 'FAIL'
        except subprocess.TimeoutExpired:
            detail, status = 'timed out', 'FAIL'
        except Exception as e:                      # a crash in a step is a failure, not a pass
            detail, status = f'{type(e).__name__}: {e}', 'FAIL'
        dt = time.time() - t0
        line = ' '.join(detail.split()) if status != 'FAIL' else detail.split('\n')[0]
        print(f'{chr(13) if tty else ""}  {name:18} {status}  ({dt:.0f} s)  {line}')
        if status == 'FAIL' and '\n' in detail:
            print('      ' + detail.replace('\n', '\n      '))
        results.append(dict(step=name, tier=tier, checks=what, needs=needs, status=status,
                            seconds=round(dt, 1), detail=detail))
    counts = {s: sum(r['status'] == s for r in results) for s in ('PASS', 'SKIP', 'FAIL')}
    verdict, exit_status, reason = judge(results, a.strict)
    print(f"\n{counts['PASS']} passed, {counts['SKIP']} skipped, {counts['FAIL']} failed\n"
          f'{verdict}: {reason}')
    report = dict(bundle='cosmic-covenant', version=version, tier=None if a.only else a.tier,
                  strict=a.strict, verified=verdict == 'VERIFIED', verdict=verdict, reason=reason,
                  exit_status=exit_status, platform=platform.platform(),
                  python=platform.python_version(), started=started, counts=counts, steps=results)
    with open(a.json, 'w', encoding='utf-8') as f:
        json.dump(report, f, indent=1)
    if not a.keep:
        shutil.rmtree(os.path.dirname(ctx.work), ignore_errors=True)
    return exit_status


if __name__ == '__main__':
    sys.exit(main())
