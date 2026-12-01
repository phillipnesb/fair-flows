#!/usr/bin/env python3
"""Write MANIFEST.sha256 (sha256sum format) for every file of the bundle. Run before packaging;
check with `python3 verify.py --only integrity` or `sha256sum -c MANIFEST.sha256`."""
import hashlib, os
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SKIP_DIRS = {'.lake', '__pycache__', '.git'}
SKIP_FILES = {'MANIFEST.sha256', 'verify-report.json', '.git'}
lines = []
for d, dirs, files in os.walk(ROOT):
    dirs[:] = sorted(x for x in dirs if x not in SKIP_DIRS)
    for f in sorted(files):
        rel = os.path.relpath(os.path.join(d, f), ROOT).replace(os.sep, '/')
        if rel in SKIP_FILES:
            continue
        lines.append(f'{hashlib.sha256(open(os.path.join(d, f), "rb").read()).hexdigest()}  {rel}')
open(os.path.join(ROOT, 'MANIFEST.sha256'), 'w').write('\n'.join(sorted(lines, key=lambda l: l[66:])) + '\n')
print(f'{len(lines)} files hashed into MANIFEST.sha256')
