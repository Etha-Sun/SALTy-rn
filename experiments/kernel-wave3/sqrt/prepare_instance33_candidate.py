"""Rebuild the recommended annotation snapshot from hash-checked frozen inputs."""
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def prepare(name):
    if not re.fullmatch(r"[A-Za-z0-9_-]+", name):
        raise ValueError("Unsafe build name")
    candidate = HERE / 'candidate-instance-v33'
    lock = json.loads((candidate / 'input-lock.json').read_text())
    manifest = ROOT / lock['case_manifest']
    if sha(manifest) != lock['case_manifest_sha256'] or sha(candidate / 'proof.patch') != lock['proof_sha256']:
        raise RuntimeError('Candidate or frozen manifest hash changed')
    data = json.loads(manifest.read_text())
    dest = HERE / '.build' / 'candidates' / name
    dest.mkdir(parents=True, exist_ok=False)
    plain, annotated = dest / 'plain', dest / 'annotated'
    plain.mkdir()
    for name, item in data['files'].items():
        source = ROOT / item['path']
        if sha(source) != item['sha256'] or Path(name).name != name:
            raise RuntimeError('Frozen input changed: ' + name)
        shutil.copyfile(source, plain / name)
    shutil.copytree(plain, annotated)
    subprocess.run(['patch', '--batch', '--fuzz=0', '-p1', '-i', str(candidate / 'proof.patch')],
                   cwd=annotated, check=True, capture_output=True, text=True, timeout=30)
    actual = {p.name: sha(p) for p in annotated.iterdir() if p.is_file()}
    if actual != lock['annotated_sha256']:
        raise RuntimeError('Rebuilt candidate differs from the pinned diagnostic snapshot')
    spec = importlib.util.spec_from_file_location('frozen_checker', ROOT / 'tools/shim_c_check.py')
    core = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(core)
    audit = dest / 'audit-annotated'
    shutil.copytree(annotated, audit)
    raw_equal = {}
    for name in data['files']:
        if Path(name).suffix not in {'.c', '.h'}:
            if (plain / name).read_bytes() != (annotated / name).read_bytes():
                raise RuntimeError('Non-C input changed: ' + name)
            continue
        before, after = (plain / name).read_text(), (annotated / name).read_text()
        restored = core.restore_assert_locations(before, after, './' + name)
        (audit / name).write_text(restored)
        raw_equal[name] = core.guard.raw_c_tokens(before) == core.guard.raw_c_tokens(restored)
        for match in core.guard.LEX.finditer(after):
            annotation = match.group()
            if not annotation.startswith(('/*@', '//@')):
                continue
            if re.search(r'\b(axiom|axiomatic|assume|admit)\b', annotation):
                raise RuntimeError('Unchecked assumption in ' + name)
            if re.match(r'(?:/\*@|//@)\s*ghost\b', annotation) and core.ghost_has_prototype(annotation):
                raise RuntimeError('Ghost prototype without checked body in ' + name)
    a, _ = core.guard.clang_tokens(plain, 'clang-14')
    b, _ = core.guard.clang_tokens(audit, 'clang-14')
    report = {'candidate': lock['candidate'], 'raw_tokens_identical': all(raw_equal.values()),
              'per_file': raw_equal, 'clang_tokens_identical': a == b, 'tokens': len(a),
              'spec_bytes_identical': (plain / 'spec.h').read_bytes() == (annotated / 'spec.h').read_bytes(),
              'annotated_sha256': actual, 'proof_sha256': lock['proof_sha256'],
              'scope': 'Source identity only; WP body, call preconditions, RTE, frame and globals require separate checks.'}
    if not all([report['raw_tokens_identical'], report['clang_tokens_identical'], report['spec_bytes_identical']]):
        raise RuntimeError('Frozen C/spec source guard failed')
    (dest / 'guard.json').write_text(json.dumps(report, indent=2) + '\n')
    return dest


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--name', required=True)
    print(prepare(parser.parse_args().name))
