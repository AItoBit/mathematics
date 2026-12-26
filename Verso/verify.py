"""Compare native Verso modules, page registers and Lean axiom reports."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
EXPECTED = {
    'AlgebraicTopology': 186,
    'FunctionalAnalysis': 123,
    'NonlinearDynamics': 119,
    'SamplingTechniques': 90,
    'Probability': 230,
}
FOUNDATIONS = {'propext', 'Quot.sound', 'Classical.choice'}


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def run(*command):
    result = subprocess.run(command, cwd=ROOT, capture_output=True, encoding='utf8')
    check(result.returncode == 0, result.stdout + result.stderr)
    return result.stdout + result.stderr


def dependencies(transcript):
    check(not re.search('warning:|error:', transcript), 'Unexpected Lean diagnostic')
    return [(name, sorted(t.strip() for t in values.split(',') if t.strip()))
            for name, values in re.findall(
                r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                transcript, re.MULTILINE)]


def verify(module, count, live):
    directory = ROOT / 'Checks' / module
    report = json.loads((directory / 'check.json').read_text(encoding='utf8'))
    with (directory / 'register.csv').open(encoding='utf-8-sig', newline='') as f:
        rows = list(csv.DictReader(f))
    source = (ROOT / (module + '.lean')).read_bytes()
    check(hashlib.sha256(source).hexdigest() == report['sha256'], f'Stale source report for {module}')
    text = source.decode('utf8')
    check(not re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide)\b', text), module)
    check(report['status'] == 'named-check-passed' and report['exit_code'] == 0, module)
    names = [row['Declaration'] for row in rows]
    check(count == len(rows) == len(set(names)) == text.count('\n### '), module)
    check(report['targets'] == names, f'Unexpected order in {module}')
    lines = text.splitlines()
    for row in rows:
        a, b = int(row['Block starts']), int(row['Block ends'])
        name = row['Declaration'].split('.', 1)[1]
        check(1 <= a <= b <= len(lines), name)
        check(re.findall(r"^(?:theorem|lemma) ([\w']+)", '\n'.join(lines[a-1:b]),
                         re.MULTILINE) == [name], name)
    audit = directory / 'Audit.lean'
    check(audit.read_text(encoding='utf8').splitlines() ==
          ['import ' + module, ''] +
          [cmd + name for name in names for cmd in ['#check @', '#print axioms ']], module)
    expected = [(name, report['axioms'][name]) for name in names]
    check(all(set(deps) <= FOUNDATIONS for _, deps in expected), f'Unexpected axioms in {module}')
    previous = (directory / 'types-and-axioms.txt').read_bytes()
    check(hashlib.sha256(previous).hexdigest() == report['transcript_sha256'], module)
    check(dependencies(previous.decode('utf8')) == expected, f'Recorded audit mismatch in {module}')
    if live:
        actual = run('lake', 'env', 'lean', str(audit.relative_to(ROOT)))
        check(dependencies(actual) == expected, f'Live audit mismatch in {module}')
    print(f'{module} · {count} named results')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--recorded', action='store_true', help='Only inspect the recorded evidence.')
    args = parser.parse_args()
    if args.recorded:
        print('Recorded checks only. No compiler was run.')
    else:
        print(run('lake', 'env', 'lean', '--version'))
        run('lake', 'build')
    for module, count in EXPECTED.items():
        verify(module, count, not args.recorded)
