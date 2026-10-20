#!/usr/bin/env python3
"""Create a fresh final-path candidate; never admit it or replace an existing path."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
COPY_FILES = {
    'shim.h', 'integer-qu8-f32-vcvt.c', 'neon.c', 'rvv.c', 'spec.h',
    'harness.c', 'interface.json', 'unit.c', 'integer.driver',
}
PROOF_SHA = '28a24ec2b319db26c4b9aaa707ccb94c3853beac046ac50645d24d8be2b1c61b'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build(destination):
    target = (ROOT / destination).resolve()
    if not target.is_relative_to(ROOT / 'verified') or target == ROOT / 'verified':
        raise SystemExit('Destination must be a new directory under verified/.')
    if target.exists():
        raise SystemExit('Destination already exists; nothing overwritten: ' + str(target))
    frozen = json.loads((HERE / 'frozen.json').read_text())
    # Validate every source, tool, model-lock and ordering launcher before writing.
    for name, item in frozen['files'].items():
        source = ROOT / item['path']
        if sha(source) != item['sha256']:
            raise SystemExit('Staged or pinned input changed: ' + name)
    if sha(HERE / 'proof.patch') != PROOF_SHA:
        raise SystemExit('Candidate proof changed.')
    sources = {name: dict(item) for name, item in frozen['files'].items()}
    # mkdir is exclusive: it also rejects a target appearing after the check above.
    target.mkdir(parents=True, exist_ok=False)
    for name in sorted(COPY_FILES):
        item = frozen['files'][name]
        shutil.copyfile(ROOT / item['path'], target / name)
        item['path'] = str((target / name).relative_to(ROOT))
    shutil.copyfile(HERE / 'proof.patch', target / 'proof.patch')
    frozen['proof_patches'] = [str((target / 'proof.patch').relative_to(ROOT))]
    frozen['package_staging'] = {
        'status': 'candidate-awaiting-admission',
        'staging': str(HERE.relative_to(ROOT)),
        'staging_frozen_sha256': sha(HERE / 'frozen.json'),
        'builder_sha256': sha(Path(__file__).resolve()),
        'proof_sha256': PROOF_SHA,
        'admission_requires': [
            'complete candidate v3 full run',
            'complete independent original-checker full run',
            'fresh canonical full closure at this exact final package path',
        ],
        'verified_manifest_changed': False,
    }
    (target / 'frozen.json').write_text(json.dumps(frozen, indent=2) + '\n')
    shutil.copyfile(HERE / 'README.zh-CN.md', target / 'README.zh-CN.md')
    provenance = {
        'status': 'candidate-awaiting-admission',
        'source_files': sources,
        'copied_files': {name: sha(target / name) for name in sorted(COPY_FILES)},
        'proof_sha256': PROOF_SHA,
        'frozen_sha256': sha(target / 'frozen.json'),
        'tools_and_model_paths_preserved': True,
        'verified_manifest_changed': False,
    }
    (target / 'package-provenance.json').write_text(json.dumps(provenance, indent=2) + '\n')
    print(json.dumps({'candidate': str(target.relative_to(ROOT)),
                      'frozen_sha256': provenance['frozen_sha256'],
                      'status': 'candidate-awaiting-admission'}, indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('destination', nargs='?', default='verified/qu8-f32-vcvt-v3')
    build(parser.parse_args().destination)
