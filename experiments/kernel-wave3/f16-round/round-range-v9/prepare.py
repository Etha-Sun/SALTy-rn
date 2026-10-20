#!/usr/bin/env python3
"""Rebuild latest round proof inputs from persistent pinned plain sources."""
from pathlib import Path
import argparse
import hashlib
import json
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / 'tools'))
import shim_c_campaign as campaign


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def prepare(destination):
    target = Path(destination).resolve()
    if target.exists():
        raise SystemExit('Use a fresh destination; nothing overwritten.')
    data = json.loads((HERE / 'inputs.json').read_text())
    for name, item in data['plain'].items():
        if sha(HERE / 'plain' / name) != item['sha256']:
            raise SystemExit('Persistent plain input changed: ' + name)
    if sha(HERE / 'proof.patch') != data['proof_sha256']:
        raise SystemExit('Proof changed.')
    if sha(HERE / 'controls.c') != data['controls_sha256']:
        raise SystemExit('Controls changed.')
    target.mkdir(parents=True, exist_ok=False)
    shutil.copytree(HERE / 'plain', target / 'plain')
    shutil.copytree(HERE / 'plain', target / 'annotated')
    result = subprocess.run(['patch', '--batch', '--fuzz=0', '-p1', '-i',
                             str(HERE / 'proof.patch')], cwd=target / 'annotated',
                            capture_output=True, text=True, timeout=30)
    (target / 'patch.log').write_text(result.stdout + result.stderr)
    if result.returncode:
        raise SystemExit('Strict proof patch replay failed.')
    checked = {}
    for name in data['plain']:
        if Path(name).suffix not in {'.c', '.h'}:
            continue
        original = (target / 'plain' / name).read_text()
        patched = (target / 'annotated' / name).read_text()
        patched = campaign.core.restore_assert_locations(original, patched, './' + name)
        (target / 'annotated' / name).write_text(patched)
        if campaign.guard.raw_c_tokens(original) != campaign.guard.raw_c_tokens(patched):
            raise SystemExit('Ordinary C tokens changed: ' + name)
        checked[name] = sha(target / 'annotated' / name)
    if (target / 'plain/spec.h').read_bytes() != (target / 'annotated/spec.h').read_bytes():
        raise SystemExit('Public spec changed.')
    a, _ = campaign.guard.clang_tokens(target / 'plain', 'clang-14')
    b, _ = campaign.guard.clang_tokens(target / 'annotated', 'clang-14')
    if a != b:
        raise SystemExit('Preprocessed C tokens changed.')
    shutil.copyfile(HERE / 'controls.c', target / 'annotated/control.c')
    checked['control.c'] = sha(target / 'annotated/control.c')
    report = {'passed': True, 'canonical_restore': True, 'tokens': len(a),
              'proof_sha256': data['proof_sha256'], 'generated': checked,
              'persistent_inputs_sha256': sha(HERE / 'inputs.json'),
              'public_spec_bytes_equal': True, 'destination': str(target)}
    (target / 'source-guard.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('destination')
    arguments = parser.parse_args()
    prepare(arguments.destination)
