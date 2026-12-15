from hashlib import sha256
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parent
MODULES = ('Boson', 'Optics', 'Scalar')
AXIOMS = '[propext, Classical.choice, Quot.sound]'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def run(*command):
    print('$', *command, flush=True)
    result = subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    print(result.stdout, end='', flush=True)
    result.check_returncode()
    require(not re.search(r'\b(warning|error):', result.stdout, re.I), 'diagnostics')
    return result.stdout


def verify():
    sums = ROOT / 'SHA256SUMS'
    if sums.exists():
        for line in sums.read_text().splitlines():
            digest, name = line.split('  ', 1)
            require(sha256((ROOT / name).read_bytes()).hexdigest() == digest, name)
    names = set()
    for module in MODULES:
        source = (ROOT / (module + '.lean')).read_text()
        require(not re.search(r'\b(sor' + r'ry|ad' + r'mit|native_' + r'decide|axiom)\b', source), module)
        declarations = re.findall(r'^(?:theorem|lemma) (\w+)', source, re.M)
        require(sorted(declarations) == sorted(re.findall(r'^#print axioms (\w+)', source, re.M)), module)
        prefix = '' if module == 'Scalar' else 'Photon.'
        names.update(prefix + name for name in declarations)
    require('version 4.35.0,' in run('lean', '--version'), 'toolchain')
    output = run('lake', 'build')
    reports = re.findall(r"'([^']+)' depends on axioms: (\[[^\n]*\])", output)
    require({name for name, _ in reports} == names, 'incomplete axiom reports')
    require(all(deps == AXIOMS for _, deps in reports), 'unexpected dependencies')
    replay = run('lake', 'env', 'leanchecker', '--verbose', *MODULES)
    for module in MODULES:
        require('replaying ' + module in replay.splitlines(), 'replay missing: ' + module)
    print(f'Checked {len(names)} theorem reports and replayed {len(MODULES)} modules.')


if __name__ == '__main__':
    verify()
