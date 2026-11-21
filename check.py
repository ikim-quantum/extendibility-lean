#!/usr/bin/env python3
"""Reproduce the publication checks. Requires Python 3, Elan, and network for missing dependencies."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def verify_sources():
    manifest = json.loads((ROOT / 'source-manifest.json').read_text())
    expected = set()
    for item in manifest['files']:
        path = ROOT / item['package']
        expected.add(item['package'])
        if not path.is_file():
            raise RuntimeError('Missing source: ' + item['package'])
        if hashlib.sha256(path.read_bytes()).hexdigest() != item['sha256']:
            raise RuntimeError('Source hash differs from publication snapshot: ' + item['package'])
    actual = {str(p.relative_to(ROOT)) for p in ROOT.rglob('*.lean')
              if not any(part in {'.lake', '.git', '.elan', '.cache'} for part in p.relative_to(ROOT).parts)}
    if actual != expected:
        raise RuntimeError('Source inventory differs: ' + repr(sorted(actual ^ expected)))
    print(f'Source hashes verified: {len(expected)} Lean files', flush=True)

def verify_axiom_report(path, expected_count):
    text = path.read_text()
    entries = re.findall(r"'([^\n]+)' depends on axioms: \[([^\]]*)\]", text)
    if len(entries) != expected_count:
        raise RuntimeError(f'{path.name}: expected {expected_count} declarations, found {len(entries)}')
    for declaration, raw in entries:
        axioms = {x.strip() for x in raw.split(',') if x.strip()}
        if not axioms <= ALLOWED:
            raise RuntimeError(f'{declaration}: unexpected axioms {sorted(axioms - ALLOWED)}')
    print(f'Axiom report verified: {len(entries)} declarations ({path.name})', flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-only', action='store_true', help='check only the source inventory and SHA-256 hashes')
    parser.add_argument('--cache', action='store_true', help='fetch Mathlib compiled caches before building both projects')
    args = parser.parse_args()
    verify_sources()
    if args.source_only:
        return
    logs = ROOT / '.lake' / 'verification'
    logs.mkdir(parents=True, exist_ok=True)
    def run(name, directory, command):
        output = logs / (name + '.txt')
        print(f'Checking {name} ...', flush=True)
        with output.open('w') as stream:
            result = subprocess.run(command, cwd=ROOT / directory, stdout=stream, stderr=subprocess.STDOUT)
        if result.returncode:
            print(output.read_text()[-12000:], file=sys.stderr)
            raise RuntimeError(f'{name} failed (exit {result.returncode}); full output: {output}')
        return output
    if args.cache:
        run('paper-cache', 'formalization', ['lake', 'exe', 'cache', 'get'])
        run('cmi-cache', 'cmi', ['lake', 'exe', 'cache', 'get'])
    paper = ROOT / 'formalization'
    modules = ['ExtendibilityPaper'] + [
        '.'.join(p.relative_to(paper).with_suffix('').parts)
        for p in sorted((paper / 'ExtendibilityPaper').rglob('*.lean'))]
    run('paper-build', 'formalization', ['lake', 'build', *modules])
    verify_axiom_report(run('paper-axioms', 'formalization', ['lake', 'env', 'lean', 'AxiomAudit.lean']), 763)
    for script in sorted((paper / 'build').glob('*.lean')):
        run('diagnostic-' + script.stem, 'formalization', ['lake', 'env', 'lean', str(script.relative_to(paper))])
    run('cmi-build', 'cmi', ['lake', 'build'])
    verify_axiom_report(run('cmi-axioms', 'cmi', ['lake', 'env', 'lean', 'AxiomAudit.lean']), 4)
    run('qiclean-build', 'vendor/QICLean', ['lake', 'build'])
    print('All publication checks passed. Logs: ' + str(logs), flush=True)

if __name__ == '__main__':
    try:
        main()
    except (OSError, RuntimeError, ValueError) as error:
        print(str(error), file=sys.stderr)
        raise SystemExit(1)
