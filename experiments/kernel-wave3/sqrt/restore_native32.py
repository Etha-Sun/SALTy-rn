"""Independent native32 diagnostic model; do not alter a historical model lock.

The frontend is reconstructed byte-for-byte from the v6 source audit.  The
untracked v6 FloatBits32 helper modules are unavailable, so this version uses
the earlier direct native SMT codec, with no codec inverse axioms.  Z3 has the
exact encoder; CVC5 leaves the encoder uninterpreted conservatively.
"""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
OLD = ROOT.parent / 'shim-c/experiments/shim-c-v2'
RECOVERY = OLD / 'environment-recovery-local/.build'
OUT = HERE / 'model-native32-direct'
UPSTREAM = ROOT / 'experiments/codex-kernel-wave1/float-bits'

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    if OUT.exists():
        raise SystemExit('Use a fresh model namespace')
    OUT.mkdir()
    (OUT / '.gitignore').write_text('.build/\nwp-share/\n')
    (OUT / '.build').mkdir()
    source = OUT / '.build/source'
    subprocess.run(['cp', '-a', '--reflink=auto',
                    str(RECOVERY / 'source/frama-c-33.0-Arsenic'), str(source)], check=True)
    patches = [
        UPSTREAM / 'model-native-bytes32/mem-bytes-native32.patch',
        UPSTREAM / 'model-native-bytes32-v2/nan-filter-native.patch',
        UPSTREAM / 'model-native-bytes32-v5-bookkeeping/trivial-child-stats.patch',
        UPSTREAM / 'model-native-bytes32-v6-no-pointer-range/no-pointer-range.patch',
    ]
    for patch in patches:
        subprocess.run(['patch', '--batch', '--fuzz=0', '-p1', '-i', str(patch)],
                       cwd=source, check=True)
    expected = json.loads((UPSTREAM / 'model-native-bytes32-v6-no-pointer-range/source-audit.json').read_text())['source_after']
    mismatches = [name for name, digest in expected.items()
                  if not (source / name).is_file() or sha(source / name) != digest]
    if mismatches:
        raise RuntimeError('Frontend source differs from original v6: ' + repr(mismatches))
    share = OUT / 'wp-share'
    shutil.copytree(OLD / 'handoff-model-front/wp-share', share)
    shutil.copyfile(ROOT / 'experiments/shim-c-v2/model-plus/cint.mlw', share / 'why3/frama_c_wp/cint.mlw')
    for endian in ['le', 'be']:
        relative = 'why3/frama_c_wp/membytes_' + endian + '.mlw'
        shutil.copyfile(ROOT / 'experiments/shim-c-v2/model-integer-byte-v2' / relative, share / relative)
    p = share / 'why3/frama_c_wp/cfloat.mlw'
    text = p.read_text()
    index = text.rindex('\nend')
    p.write_text(text[:index] + '\n  (* Native decoder and non-NaN encoder; no inverse axioms. *)\n  function repr_decode32 int : f32\n  function repr_encode32 f32 : int\n' + text[index:])
    for prover in ['z3', 'cvc5']:
        text = (OLD / 'handoff-model-front' / (prover + '.drv')).read_text()
        text += '\ntheory frama_c_wp.cfloat.Cfloat\n syntax function repr_decode32 "((_ to_fp 8 24) ((_ int2bv 32) %1))"\n'
        if prover == 'z3':
            text += ' syntax function repr_encode32 "(bv2nat (fp.to_ieee_bv %1))"\n'
        text += 'end\n'
        (OUT / (prover + '.drv')).write_text(text)
    shutil.copyfile(UPSTREAM / 'model-native-bytes32-v6-no-pointer-range/acsl-bits.driver', OUT / 'acsl-bits.driver')
    config = (OLD / 'handoff-model-front/why3.conf').read_text()
    for prover in ['z3', 'cvc5']:
        config = config.replace(str(OLD / 'handoff-model-front' / (prover + '.drv')), str(OUT / (prover + '.drv')))
    (OUT / 'why3.conf').write_text(config)
    switch = RECOVERY / 'opam/shim-local'
    env = dict(os.environ, PATH=str(switch / 'bin') + ':' + os.environ['PATH'],
               OCAMLPATH=str(switch / 'lib'),
               LD_LIBRARY_PATH=str(RECOVERY / 'gmp/lib'))
    dune = str(switch / 'bin/dune')
    commands = [[dune, 'build', '-j', '4', '--release', '--promote-install-files=false', '@install'],
                [dune, 'install', '--prefix=' + str(OUT / '.build/install'), '--release']]
    (OUT / 'build-command.json').write_text(json.dumps(commands, indent=2) + '\n')
    with (OUT / 'build.log').open('w') as log:
        for command in commands:
            subprocess.run(command, cwd=source, env=env, stdout=log, stderr=subprocess.STDOUT,
                           check=True, timeout=900)
    report = {
        'frontend_source_exact_v6': True, 'frontend_files_checked': len(expected),
        'upstream_v6_source_audit_sha256': sha(UPSTREAM / 'model-native-bytes32-v6-no-pointer-range/source-audit.json'),
        'patches': {str(p.relative_to(ROOT)): sha(p) for p in patches},
        'share_delta_from_v6': 'Missing untracked FloatBits32 helper modules replaced by direct native codec declarations and SMT syntax. No codec inverse axiom or assumed theorem.',
        'z3_encoder': 'Native fp.to_ieee_bv; only used for non-NaN stores by the v6 frontend.',
        'cvc5_encoder': 'Uninterpreted conservative abstraction.',
        'qualification': 'Not qualified; positive/negative controls and source audit required.',
    }
    (OUT / 'reconstruction.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))

if __name__ == '__main__':
    main()
