"""Recheck the two independent Lean files with no project dependencies."""
from pathlib import Path
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parent
LEAN = os.environ.get('LEAN', 'lean')
TARGETS = {
    'Ladders': ('full_trace', 'one_row', 'synchronize', 'not_stationary',
                'no_cofinal_table', 'large_block', 'uniform_block', 'no_read_ladder'),
    'Projection': ('push_ultra', 'push_complete', 'push_fine', 'push_normal',
                   'push_concentrates', 'trace_formula'),
}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def lean(*args):
    p = subprocess.run([LEAN, *args], cwd=ROOT, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(p.stdout, end='')
    if p.returncode:
        raise SystemExit(p.returncode)
    return p.stdout


def main():
    version = lean('--version')
    if not re.search(r'\bversion 4\.12\.0\b', version):
        raise SystemExit('Expected Lean 4.12.0; see lean-toolchain.')
    for ns, names in TARGETS.items():
        result = lean('-DwarningAsError=true', ns + '.lean')
        found = set()
        for line in result.splitlines():
            if not line.strip():
                continue
            m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line)
            if not m:
                raise SystemExit('Unrecognized Lean output: ' + line)
            if m[1] in found:
                raise SystemExit('Duplicate report: ' + m[1])
            found.add(m[1])
            deps = {x.strip() for x in (m[2] or '').split(',') if x.strip()}
            if deps - ALLOWED:
                raise SystemExit('Unexpected dependencies: ' + repr(deps - ALLOWED))
        expected = {ns + '.' + name for name in names}
        if found != expected:
            raise SystemExit('Mismatched audit targets: ' + repr(found ^ expected))
    print('PASS: both files elaborated; 14 selected dependency reports checked.')
    print('Scope: abstract combinatorics and projection only; see FORMALIZATION.md.')


if __name__ == '__main__':
    main()
