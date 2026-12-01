#!/usr/bin/env python3
"""Build the phone page: inline checks.js and record the report fingerprint.
  python3 phone/build.py [zip-sha256]   -> phone/covenant-pocket-witness.html
Needs Node.js only to compute the expected fingerprint; the result is one self-contained file."""
import hashlib, os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
VERSION = '1.8.2'
js = open(os.path.join(HERE, 'checks.js'), encoding='utf-8').read()
text = subprocess.run(['node', '-e', "process.stdout.write(require(process.argv[1]).runChecks().text)",
                       os.path.join(HERE, 'checks.js')], capture_output=True, check=True).stdout
report = hashlib.sha256(text).hexdigest()
page = open(os.path.join(HERE, 'page.template.html'), encoding='utf-8').read()
page = (page.replace('__CHECKS__', js.replace("if(typeof module!=='undefined')module.exports={runChecks,fairShares};", ''))
            .replace('__REPORT__', report).replace('__ZIP__', sys.argv[1] if len(sys.argv) > 1 else '')
            .replace('__VERSION__', VERSION))
out = sys.argv[2] if len(sys.argv) > 2 else os.path.join(HERE, 'covenant-pocket-witness.html')
open(out, 'w', encoding='utf-8', newline='\n').write(page)
print(report)
