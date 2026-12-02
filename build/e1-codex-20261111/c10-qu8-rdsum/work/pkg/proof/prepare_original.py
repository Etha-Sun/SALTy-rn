"""Replay the pinned lowering and the user-signed QCP compatibility patch.

This preparation is independent of the pending shared floor contract.
It never treats prepared C as a whole-kernel proof.
"""
import argparse
import hashlib
import json
import subprocess
import time
from pathlib import Path
from paths import PKG, LIB, REPO

p = argparse.ArgumentParser()
p.add_argument('--jobs', type=int, required=True)
p.add_argument('--run-dir', required=True)
a = p.parse_args()
assert a.jobs == 32
R = Path(a.run_dir).resolve()
R.mkdir(parents=True, exist_ok=False)
ledger = json.loads((PKG / 'ledger.json').read_text())
records = []
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def save(**kw):
    state = dict(
        jobs=a.jobs, whole_kernel_verified=False, partial=True,
        scope='original A lowering and signed compatibility replay only',
        commands=records)
    state.update(kw)
    (R / 'status.json').write_text(json.dumps(state, indent=2) + '\n')
def run(cmd, log, cwd=R):
    start = time.time()
    with (R / log).open('w') as stream:
        result = subprocess.run(cmd, cwd=cwd, stdout=stream,
                                stderr=subprocess.STDOUT, timeout=300)
    records.append(dict(command=cmd, cwd=str(cwd), rc=result.returncode,
                        seconds=time.time()-start, log=log,
                        env_overrides={'RVV_PTR_LOWER_REPO':str(REPO)}))
    save(rc=3)
    if result.returncode:
        raise RuntimeError(f'{log}: rc={result.returncode}')

try:
    for name, expected in ledger['sources'].items():
        assert sha(PKG / name) == expected, name
    for name, expected in ledger['tools']['pinned_files'].items():
        assert sha(PKG / name) == expected, name
    for name, item in ledger['library']['headers'].items():
        assert sha(LIB / name) == item['sha256'], name
    run(['python3', str(PKG / 'tools/rvv_ptr_lower/rvv_ptr_lower.py'),
         str(PKG / 'impl/qu8-rdsum.A-neon.c'), '--isa', 'neon', '--entry', 'test_neon',
         '--out-dir', str(R / 'native')], 'native-lower.log')
    native_meta = json.loads((R / 'native/qu8-rdsum.A-neon.normalization.json').read_text())
    floor_rules = [e for e in native_meta['rewrites'] if e['rule'] == 'R53']
    assert len(floor_rules) == 1 and floor_rules[0]['provider'] == 'qcp_floor_u64'
    assert 'qcp_floor_i64' not in (R / 'native/qu8-rdsum.A-neon.normalized.c').read_text()
    # Declaration-only parsing environment; all executable rewrites come from the pinned tool.
    preamble = (PKG / 'proof/preprocess/neon-preamble.h').read_text()
    import re
    preamble = re.sub(r'#include "[^"]*/neon_types.h"',
                      '#include "' + str(LIB / 'neon/neon_types.h') + '"', preamble)
    (R / 'preamble.h').write_text(preamble)
    run(['gcc', '-x', 'c', '-E', '-P', '-CC', '-nostdinc', '-I', str(LIB / 'neon'), '-include', str(R / 'preamble.h'),
         '-fmacro-prefix-map=' + str(R / 'native/qu8-rdsum.A-neon.normalized.c') + '=impl/qu8-rdsum.A-neon.c',
         str(R / 'native/qu8-rdsum.A-neon.normalized.c'), '-o', str(R / 'neon.i')], 'preprocess.log', cwd=PKG)
    run(['python3', str(PKG / 'tools/rvv_ptr_lower/rvv_ptr_lower.py'),
         str(R / 'neon.i'), '--isa', 'neon', '--preprocessed', '--entry', 'test_neon',
         '--config', str(PKG / 'tools/rvv_ptr_lower/config-neon-xc.json'),
         '--out-dir', str(R / 'lowered')], 'lower.log')
    lowered = R / 'lowered/neon.normalized.c'
    expected = PKG / 'proof/lowered/neon/neon.normalized.c'
    assert lowered.read_bytes() == expected.read_bytes(), 'pinned lowering replay drift'
    for name in ['qcp_floor_u64_host.h', 'qcp_floor_u64.proto.h']:
        assert (R / 'native' / name).read_bytes() == (PKG / 'proof/lowered/neon' / name).read_bytes(), name
    for name in ['qcp_neon_ptr_ops.h', 'qcp_neon_ptr_ops.proto.h']:
        assert (R / 'lowered' / name).read_bytes() == (PKG / 'proof/lowered/neon' / name).read_bytes(), name
    run(['python3', str(PKG / 'tools/rvv_ptr_lower/rvv_ptr_lower.py'),
         str(PKG / 'impl/qu8-rdsum.Bopt-rvv.c'), '--isa', 'rvv', '--entry', 'test_rvv',
         '--config', str(PKG / 'tools/rvv_ptr_lower/config.json'),
         '--out-dir', str(R / 'rvv-lowered')], 'rvv-lower.log')
    for name in ['qu8-rdsum.Bopt-rvv.lowered.c', 'qcp_rvv_ptr_ops.h', 'qcp_rvv_ptr_ops.proto.h']:
        assert (R / 'rvv-lowered' / name).read_bytes() == (PKG / 'proof/lowered/rvv' / name).read_bytes(), name
    patch = PKG / 'compatibility/01-neon-channels-selfassign.patch'
    approval = ledger['compatibility_rewrites'][0]
    assert sha(patch) == approval['patch_sha256']
    assert approval['user_approved'] is True
    patched = R / 'neon.signed.c'
    patched.write_bytes(lowered.read_bytes())
    run(['patch', '--batch', '--fuzz=0', str(patched), str(patch)], 'patch.log')
    original = lowered.read_text()
    signed = patched.read_text()
    addition = '      channels = channels;\n'
    assert original.count(addition) == 0 and signed.count(addition) == 1
    assert signed.replace(addition, '', 1) == original
    pins = dict(original_lowered_sha256=sha(lowered), signed_lowered_sha256=sha(patched),
                patch_sha256=sha(patch), only_change='one channels self-assignment',
                patch_fuzz=0, user_approved=True)
    if approval.get('original_lowered_sha256'):
        assert pins['original_lowered_sha256'] == approval['original_lowered_sha256']
        assert pins['signed_lowered_sha256'] == approval['signed_lowered_sha256']
    (R / 'replay.json').write_text(json.dumps(pins, indent=2) + '\n')
    save(rc=0, preparation_complete=True, partial=False, **pins)
except Exception as error:
    save(rc=1, preparation_complete=False, error=str(error))
    raise
