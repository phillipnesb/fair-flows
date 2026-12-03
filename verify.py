#!/usr/bin/env python3
"""One-command verification of the Cosmic Covenant bundle.

    python3 verify.py                 # standard tier: everything this machine can run
    python3 verify.py --tier quick    # Python 3 only (no compiler, no Lean): about a minute
    python3 verify.py --tier full     # also difftest, kernel replay, PDFs and CBMC if installed
    python3 verify.py --list          # what each step checks and what it needs

Needs only Python 3.8+ (standard library). Every other tool is optional: a step whose tool is
missing is reported as SKIP, never silently passed. Steps run in a temporary copy of the bundle,
so the bundle itself is never modified. Exit status: 0 if no step failed (with --strict, also no
step skipped); 1 otherwise. A machine-readable record is written to verify-report.json.

Tool discovery (override with environment variables):
  C compiler   CC, else cc / gcc / clang on PATH          (64-bit GCC or Clang)
  Lean / Lake  LEAN, LAKE, else lean / lake on PATH or ~/.elan/bin (elan reads lean-toolchain)
  lean4checker LEAN4CHECKER                                 (path to the binary)
  CBMC         CBMC, else cbmc on PATH
  XeLaTeX      xelatex on PATH;  bash for the shell scripts
"""
import argparse, hashlib, json, os, platform, re, shutil, subprocess, sys, tempfile, time

ROOT = os.path.dirname(os.path.abspath(__file__))
TIERS = ['quick', 'standard', 'full']
VERSION = '1.8.2'


class Skip(Exception):
    pass


class Fail(Exception):
    pass


def run(cmd, cwd, timeout=3600, env=None):
    e = dict(os.environ)
    e['PYTHONUTF8'] = '1'          # UTF-8 files and output on every OS (Windows defaults differ)
    if env:
        e.update(env)
    p = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       timeout=timeout, env=e)
    return p.returncode, p.stdout.decode('utf-8', 'replace')


def which(*names, env_var=None, extra_dirs=()):
    if env_var and os.environ.get(env_var):
        return os.environ[env_var]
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
    code, out = run([sys.executable, 'scripts/agents.py', '--check'], ctx.work)
    if code:
        raise Fail(tail(out))
    art = json.load(open(os.path.join(ROOT, 'artifact.json'), encoding='utf-8'))
    written = count_written_theorems(ROOT)
    if art['expected_results']['theorems_written'] != written:
        raise Fail(f"artifact.json says {art['expected_results']['theorems_written']} written "
                   f'theorems; the Lean sources hold {written}')
    return ('Lean examples and numeral checks regenerate byte-for-byte from report/spec.py; '
            f'llms.txt and agents.json match artifact.json; {written} written theorems counted')


def count_written_theorems(root):
    """Lines under CosmicCovenant/ that begin with `theorem` or `private theorem`."""
    n = 0
    for d, _, files in os.walk(os.path.join(root, 'CosmicCovenant')):
        for f in sorted(files):
            if f.endswith('.lean'):
                for line in open(os.path.join(d, f), encoding='utf-8'):
                    if re.match(r'(private )?theorem ', line):
                        n += 1
    return n


def step_sandpile(ctx):
    code, out = run([sys.executable, 'sandpile/tests.py'], ctx.work, timeout=1800)
    if code:
        raise Fail(tail(out))
    code2, out2 = run([sys.executable, 'sandpile/tests.py', '--break'], ctx.work, timeout=1800)
    if code2 or 'broken rule caught' not in out2:
        raise Fail('a deliberately broken topple rule was not caught: ' + tail(out2))
    return tail(out, 1) + '; a deliberately broken topple rule is caught'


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
        raise Fail(f'{v} violations of proved relay invariants')
    return (f"{sum(r['messages'] for r in new['rows'])} messages, 0 violations of proved invariants; "
            'results match the record')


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


def step_c(ctx):
    cc = which('cc', 'gcc', 'clang', env_var='CC')
    if not cc:
        raise Skip('no C compiler (set CC, or install gcc or clang)')
    exe = os.path.join(ctx.work, 'selftest' + ('.exe' if os.name == 'nt' else ''))
    code, out = run([cc, '-O2', '-o', exe, 'c/selftest.c', 'c/ccp.c'], ctx.work)
    if code:
        raise Skip(f'{os.path.basename(cc)} could not build the self-test (needs 64-bit GCC or Clang): '
                   + tail(out, 3))
    code, out = run([exe], ctx.work, timeout=1800)
    if code or ' 0 mismatches' not in out:
        raise Fail(tail(out))
    return out.strip() + f' ({os.path.basename(cc)})'


def lean_tools():
    dirs = ['~/.elan/bin']
    return (which('lean', env_var='LEAN', extra_dirs=dirs), which('lake', env_var='LAKE', extra_dirs=dirs))


def step_lean_single(ctx):
    lean, _ = lean_tools()
    if not lean:
        raise Skip('no lean (install elan: https://github.com/leanprover/elan)')
    code, ver = run([lean, '--version'], ROOT, timeout=900)
    code, out = run([lean, 'CosmicCovenant_all.lean'], ROOT, timeout=3600)
    lines = [l for l in out.strip().splitlines() if l.strip()]
    unexpected = [l for l in lines if l.strip() not in ('true', '26', '52')]
    if code or unexpected:
        raise Fail(tail(out))
    return f'checked by {ver.strip()}; outputs only the expected values'


def step_lake(ctx):
    _, lake = lean_tools()
    if not lake:
        raise Skip('no lake (install elan: https://github.com/leanprover/elan)')
    code, out = run([lake, 'build'], ctx.work, timeout=7200)
    m = re.search(r'audited declarations: (\d+) theorems, (\d+) definitions', out)
    if code or 'error' in out.lower() or not m:
        raise Fail(tail(out))
    warn = len(re.findall(r'warning', out))
    if warn:
        raise Fail(f'{warn} warnings:\n' + tail(out))
    ctx.lake_built = True
    return (f'library and tests build with 0 warnings; axiom audit passed over {m.group(1)} theorems '
            f'(only propext and Quot.sound)')


def step_difftest(ctx):
    _, lake = lean_tools()
    if not lake or not getattr(ctx, 'lake_built', False):
        raise Skip('needs the lake build step')
    code, out = run([lake, 'build', 'difftest'], ctx.work, timeout=3600)
    if code:
        raise Skip('difftest did not link here (needs a C toolchain Lean can use): ' + tail(out, 3))
    exe = os.path.join(ctx.work, '.lake', 'build', 'bin', 'difftest')
    code, out = run([exe], ctx.work, timeout=3600)
    if code or 'mismatches: 0' not in out:
        raise Fail(tail(out))
    return tail(out, 1)


def step_lean4checker(ctx):
    _, lake = lean_tools()
    chk = os.environ.get('LEAN4CHECKER')
    if not chk or not lake or not getattr(ctx, 'lake_built', False):
        raise Skip('set LEAN4CHECKER to a lean4checker binary matching the toolchain')
    for mod in ['CosmicCovenant', 'Tests']:
        code, out = run([lake, 'env', chk, mod], ctx.work, timeout=7200)
        if code:
            raise Fail(tail(out))
    return 'every module replayed through an independent kernel check'


def step_pdfs(ctx):
    bash = which('bash')
    if not (bash and which('xelatex') and getattr(ctx, 'lake_built', False)):
        raise Skip('needs bash, xelatex and the lake build step')
    for script in ['scripts/report.sh', 'scripts/guide.sh']:
        code, out = run([bash, script], ctx.work, timeout=3600)
        if code:
            raise Fail(f'{script}: ' + tail(out))
    return 'companion report and guide rebuilt with no layout warnings'


def step_cbmc(ctx):
    bash, cbmc = which('bash'), which('cbmc', env_var='CBMC')
    if not (bash and cbmc):
        raise Skip('needs bash and CBMC 6.x (set CBMC); takes about 6 minutes')
    code, out = run([bash, 'scripts/cbmc.sh'], ctx.work, timeout=7200, env={'CBMC': cbmc})
    if code or out.count('VERIFICATION SUCCESSFUL') != 3:
        raise Fail(tail(out))
    return 'C code equals the Lean specifications for all 64-bit inputs (3 harnesses)'


STEPS = [
    ('integrity', 'quick', 'Every file matches MANIFEST.sha256', 'Python', step_manifest),
    ('report-sources', 'quick', 'Generated files match their sources (report/spec.py, artifact.json)', 'Python', step_generated),
    ('coverage', 'quick', 'Every documented theorem translated; every cited name exists', 'Python', step_coverage),
    ('simulations', 'quick', 'Simulations: 0 violations, deterministic results reproduce', 'Python (NumPy optional)', step_simulations),
    ('relay-simulation', 'quick', 'Relay simulation: invariants hold, results reproduce', 'Python', step_relay),
    ('system-kernel', 'quick', 'Kernel: deterministic, credits conserved, fair, capability-safe', 'Python', step_kernel),
    ('commons', 'quick', 'Commons toolkit: fair shares, pool, lossy microgrid, steward', 'Python', step_commons),
    ('phone-page', 'quick', 'Phone page in sync; licence and pledge present', 'Python', step_phone_page),
    ('guide-numbers', 'quick', 'Every number and exercise answer in the guide', 'Python', step_guide),
    ('sandpile', 'quick', 'Sandpile mirror: Part X theorems on random cases; burning test = reachability up to 3 x 3', 'Python', step_sandpile),
    ('system-messaging', 'standard', 'Messenger and witness: encryption, Kind Delivery, attacks detected', 'Python + cryptography', step_messaging),
    ('commons-claims', 'standard', 'Signed measurement claims: same verdict for every observer', 'Python + cryptography', step_claims),
    ('phone-checks', 'standard', 'The phone page checks pass and reproduce their fingerprint', 'Node.js', step_phone_checks),
    ('c-selftest', 'standard', 'C implementation equals the Lean specifications', '64-bit GCC or Clang', step_c),
    ('lean-single-file', 'standard', 'Whole library + tests checked from one file', 'lean (elan)', step_lean_single),
    ('lake-build', 'standard', 'Lake build, kernel tests and axiom audit', 'lake (elan)', step_lake),
    ('difftest', 'full', 'Compiled C vs Lean on 10.4 million cases', 'lake + C toolchain', step_difftest),
    ('lean4checker', 'full', 'Independent replay of every proof', 'LEAN4CHECKER', step_lean4checker),
    ('pdfs', 'full', 'Rebuild report and guide PDFs', 'bash + xelatex + lake', step_pdfs),
    ('cbmc', 'full', 'C equals specification for ALL 64-bit inputs', 'bash + CBMC', step_cbmc),
]


class Ctx:
    pass


def ignore(_dir, names):
    return [n for n in names if n in ('.lake', '__pycache__', 'verify-report.json')]


def main():
    ap = argparse.ArgumentParser(description='Verify the Cosmic Covenant bundle.')
    ap.add_argument('--tier', choices=TIERS, default='standard')
    ap.add_argument('--only', help='comma-separated step names to run')
    ap.add_argument('--strict', action='store_true', help='treat skipped steps as failures')
    ap.add_argument('--keep', action='store_true', help='keep the temporary working copy')
    ap.add_argument('--json', default=os.path.join(ROOT, 'verify-report.json'))
    ap.add_argument('--list', action='store_true')
    a = ap.parse_args()
    if a.list:
        for name, tier, what, needs, _ in STEPS:
            print(f'{name:18} {tier:9} {what}  [needs: {needs}]')
        return 0
    if hasattr(sys.stdout, 'reconfigure'):
        sys.stdout.reconfigure(errors='replace')
    if sys.version_info < (3, 8):
        print('Python 3.8 or newer is required.')
        return 1
    chosen = [s for s in STEPS if TIERS.index(s[1]) <= TIERS.index(a.tier)]
    if a.only:
        names = a.only.split(',')
        chosen = [s for s in STEPS if s[0] in names]
    ctx = Ctx()
    ctx.work = os.path.join(tempfile.mkdtemp(prefix='cosmic-covenant-'), 'bundle')
    shutil.copytree(ROOT, ctx.work, ignore=ignore)
    print(f'Cosmic Covenant {VERSION} - verification ({a.tier} tier) on {platform.platform()}, '
          f'Python {platform.python_version()}')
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
        print(f'{chr(13) if tty else ""}  {name:18} {status}  ({dt:.0f} s)  '
              f'{detail.splitlines()[0] if detail else ""}')
        if status == 'FAIL' and '\n' in detail:
            print('      ' + detail.replace('\n', '\n      '))
        results.append(dict(step=name, tier=tier, checks=what, needs=needs, status=status,
                            seconds=round(dt, 1), detail=detail))
    counts = {s: sum(r['status'] == s for r in results) for s in ('PASS', 'SKIP', 'FAIL')}
    ok = counts['FAIL'] == 0 and (not a.strict or counts['SKIP'] == 0)
    print(f"\n{counts['PASS']} passed, {counts['SKIP']} skipped, {counts['FAIL']} failed - "
          + ('VERIFIED' if ok else 'NOT VERIFIED'))
    if counts['SKIP'] and not a.strict:
        print('Skipped steps need tools this machine lacks; see START_HERE.md or run in Docker.')
    report = dict(bundle='cosmic-covenant', version=VERSION, tier=a.tier, verified=ok,
                  platform=platform.platform(), python=platform.python_version(),
                  started=time.strftime('%Y-%m-%dT%H:%M:%S%z'), counts=counts, steps=results)
    with open(a.json, 'w') as f:
        json.dump(report, f, indent=1)
    if not a.keep:
        shutil.rmtree(os.path.dirname(ctx.work), ignore_errors=True)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
