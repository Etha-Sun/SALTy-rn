#!/usr/bin/env python3
"""C-017b development gate. Returns 3 after successful partial checks, never 0."""
import argparse
import concurrent.futures as cf
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time

PKG = Path(__file__).resolve().parents[1]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def contract(text, function):
    rest = text[text.index('void ' + function + '('):]
    return re.search(r'/\*@ With .*?\*/', rest, re.S)[0]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--run-dir', type=Path, required=True)
    ap.add_argument('--jobs', type=int, default=32)
    args = ap.parse_args()
    assert args.jobs == 32
    rd = args.run_dir.resolve()
    rd.mkdir(parents=True, exist_ok=False)
    state = dict(argv=[sys.executable, *sys.argv], cwd=str(Path.cwd()), jobs=32,
                 rc=1, partial=True, formal_complete=False, passed=False,
                 diagnostics_passed=False, A_body_verified=False, Bopt_body_verified=False,
                 scope='original-source replay, lowering, public declaration audit and numerical support only',
                 actual_body_contract_identity_checked=False, kernel_b1_checked=False,
                 manual_patch_unsigned=False,
                 commands=[], blocked=['fresh actual original A/Bopt body proofs at all three VLEN incomplete',
                                       'IGEMM public body connection and final equivalence incomplete'])
    tick = time.monotonic()
    try:
        ledger_path = PKG / 'ledger.json'
        ledger_sha = sha(ledger_path)
        ledger = json.loads(ledger_path.read_text())
        assert len(ledger['manual_rewrites'])==2
        for entry in ledger['manual_rewrites']:
            assert entry['signed_date']=='2026-11-12' and entry['approval_id']=='P-QCP006-batch1'
            assert not entry['manual_patch_unsigned']
            assert sha(PKG/entry['patch'])==entry['sha256']
        state['signed_compatibility_patches_registered']=True
        (rd / 'ledger.checked.json').write_bytes(ledger_path.read_bytes())

        def identities():
            assert sha(ledger_path) == ledger_sha
            for rel, digest in ledger['package_files'].items():
                assert sha(PKG / rel) == digest, rel
            for name, digest in ledger['external_tools'].items():
                assert sha(Path(name)) == digest, name
            assert not (PKG / 'variants').exists(), 'withdrawn repairs must not enter package'
            for source in PKG.rglob('*'):
                if source.is_file() and source.suffix in {'.c', '.h', '.patch'}:
                    assert not re.search('[\u3400-\u9fff]', source.read_text(errors='replace')), source


        identities()
        lib = PKG / 'vendor/intrinsics-v1.6.6'
        for line in (lib / 'SHA256SUMS').read_text().splitlines():
            digest, name = line.split(maxsplit=1)
            assert sha(lib / name) == digest, name
        headers = [lib / 'neon/neon_contracts.h'] + [lib / f'rvv/rvv_contracts_vlen{v}.h' for v in (128, 256, 512)]
        for header in headers:
            expected = ledger['package_files'][str(header.relative_to(PKG))]
            assert hashlib.sha256(header.read_bytes() + b'\n/* mutation */').hexdigest() != expected
        state['library_contract_byte_identity_and_mutation_checked'] = True
        text = (PKG / 'spec.c').read_text()
        assert contract(text, 'test_neon') == contract(text, 'test_rvv')
        assert text.count('problem_nan_free(mr,nc,kc/4,A,W,lo,hi)') == 2
        reference = contract(text, 'test_neon')
        mutations = [text.replace('problem_nan_free(mr,nc,kc/4,A,W,lo,hi) && ', '', 1),
                     text.replace('output_done(mr@pre', 'output_done(4', 1),
                     text.replace('&& cn_stride==32', '&& cn_stride==64', 1)]
        assert all(contract(m, 'test_neon') != reference for m in mutations)
        state['public_declarations_equal_and_mutation_checked'] = True
        state['public_contract_comparison'] = 'literal annotation bytes'
        igemm = (PKG / 'igemm-spec.c').read_text()
        assert contract(igemm, 'test_neon') == contract(igemm, 'test_rvv')
        igemm_reference = contract(igemm, 'test_neon')
        assert igemm.count('igemm_nan_free(') == 2
        igemm_mutant = igemm.replace('igemm_nan_free(', 'igemm_nan_free_mutant(', 1)
        assert contract(igemm_mutant, 'test_neon') != igemm_reference
        state['igemm_public_declarations_equal_and_mutation_checked'] = True
        available = int(next(line.split()[1] for line in Path('/proc/meminfo').read_text().splitlines()
                             if line.startswith('MemAvailable:'))) * 1024
        assert available >= 576 * 1024**3, '512 GiB Coq pool plus native/preparation allowance required'
        state.update(available_memory_bytes=available, configured_aggregate_coq_memory_bytes=512 * 1024**3)

        def run(component):
            name, script, expected_rc, extra = component
            cmd = [sys.executable, str(PKG / script), '--jobs', '32', '--run-dir', str(rd / name), *extra]
            limit = 6900 if name in ('rvv-igemm-r58', 'rvv-igemm-corrected02') else 1800
            start = time.monotonic()
            try:
                result = subprocess.run(['/usr/bin/timeout', '--kill-after=10', str(limit), *cmd],
                                        capture_output=True, text=True, timeout=limit+30)
                rc, output = result.returncode, result.stdout + result.stderr
            except subprocess.TimeoutExpired as exc:
                rc = 124
                output = (exc.stdout or b'').decode(errors='replace') + (exc.stderr or b'').decode(errors='replace')
            (rd / (name + '.log')).write_text(output)
            record = dict(argv=['/usr/bin/timeout', '--kill-after=10', str(limit), *cmd],
                          rc=rc, expected_rc=expected_rc, seconds=time.monotonic() - start,
                          log=name + '.log', timeout_seconds=limit)
            state['commands'].append(record)
            return name, rc == expected_rc

        # Keep the native QEMU workload separate from Coq pools. Every
        # component retains its jobs=32 configuration and original timeout.
        components = [('models', 'proof/models.py', 3, []),
                      ('lowering', 'proof/prepare_original.py', 0, [])]
        with cf.ThreadPoolExecutor(max_workers=32) as pool:
            results = dict(pool.map(run, components))
        state['components'] = results
        assert all(results.values()), results
        support = json.loads((rd / 'models/status.json').read_text())
        assert support['models_passed'] and not support['failed']
        for component in [('original', 'difftest/original_replay.py', 0, []),
                          ('conditional', 'difftest/conditional.py', 0, [])]:
            name, passed = run(component)
            state['components'][name] = passed
            assert passed
        # Finish one Coq pool before starting another; keep the 512 GiB aggregate.
        followups = [('support', 'proof/support.py', 3, []),
                     ('copy', 'difftest/copy_run.py', 0,
                      ['--a-lowering', str(rd/'lowering'), '--b-lowering', str(rd/'lowering')])]
        for component in followups:
            name, passed = run(component)
            state['components'][name] = passed
            assert passed
        numerical = json.loads((rd/'support/status.json').read_text())
        assert numerical['support_passed'] and not numerical['failed']
        copy = json.loads((rd/'copy/status.json').read_text())
        assert copy['rc'] == 0 and copy['configurations'] == 44
        assert all(h['include_and_calls_checked'] for h in copy['headers'].values())
        state['generated_copy_bodies_executed'] = True
        for name in ('original', 'conditional'):
            native = json.loads((rd / name / 'status.json').read_text())
            assert native['rc'] == 0 and native['passed'] and not native['formal_complete']
            builds = [c['argv'] for c in native['commands'] if '-target' in c['argv']]
            assert builds and all(all(p in cmd for p in ledger['compiler_premises']) for cmd in builds)
        assert (rd / 'original/actual-cex.json').read_bytes() == (PKG / 'cex/expected.json').read_bytes()
        state['original_counterexamples_reproduced'] = True
        state['conditional_sampled_comparisons_passed'] = True
        state['numerical_support_audits_passed'] = True
        name, passed = run(('neon-support', 'proof/replay_neon_support.py', 3,
                            ['--models-dir', str(rd/'models'), '--execute']))
        state['components'][name] = passed
        assert passed
        name, passed = run(('neon-assumptions', 'proof/audit_reuse.py', 3,
                            ['--replay-dir', str(rd/'neon-support')]))
        state['components'][name] = passed
        assert passed
        legacy = json.loads((rd/'neon-assumptions/status.json').read_text())
        assert legacy['assumptions_passed']
        state['legacy_neon_fields_replayed_and_audited'] = legacy['queries']
        name, passed = run(('neon-current-assumptions', 'proof/audit_igemm.py', 3,
                            ['--bundle', 'neon', '--replay-dir', str(rd/'neon-support')]))
        state['components'][name] = passed
        assert passed
        current = json.loads((rd/'neon-current-assumptions/status.json').read_text())
        assert current['assumptions_passed']
        state['current_neon_fields_replayed_and_audited'] = current['current_fields']

        # Historical support and current actual fields are counted separately.
        # Neither set substitutes for a complete Cbody/caller instance.
        name, passed = run(('igemm-support', 'proof/replay_neon_support.py', 3,
                            ['--bundle', 'igemm', '--models-dir', str(rd/'models'), '--execute']))
        state['components'][name] = passed
        assert passed
        replay = json.loads((rd/'igemm-support/status.json').read_text())
        assert replay['replay_passed'] and not replay['failed'] and not replay['pending']
        name, passed = run(('igemm-assumptions', 'proof/audit_igemm.py', 3,
                            ['--replay-dir', str(rd/'igemm-support')]))
        state['components'][name] = passed
        assert passed
        audit = json.loads((rd/'igemm-assumptions/status.json').read_text())
        assert audit['assumptions_passed']
        state['partial_igemm_fields_replayed_and_audited'] = audit['fields']
        state['historical_igemm_fields_replayed_and_audited'] = audit['historical_fields']
        state['current_igemm_fields_replayed_and_audited'] = audit['current_fields']
        for replay_name, audit_name, replay_script, audit_script, generation in [
                ('rvv-igemm-raw26', 'rvv-igemm-raw26-audit', 'proof/replay_rvv_igemm.py', 'proof/audit_rvv_igemm.py', 'raw26'),
                ('gemm-merge29b', 'gemm-merge29b-audit', 'proof/replay_gemm_merge.py', 'proof/audit_gemm_merge.py', 'merge29b'),
                ('rvv-igemm-corrected02', 'rvv-igemm-corrected02-audit', 'proof/replay_rvv_igemm.py', 'proof/audit_rvv_igemm.py', 'corrected02')]:
            name, passed = run((replay_name, replay_script, 3,
                               ['--generation', generation, '--models-dir', str(rd/'models'), '--execute']))
            state['components'][name] = passed
            assert passed
            name, passed = run((audit_name, audit_script, 3,
                               ['--generation', generation, '--replay-dir', str(rd/replay_name)]))
            state['components'][name] = passed
            assert passed
            checked = json.loads((rd/audit_name/'status.json').read_text())
            assert checked['assumptions_passed']
            state[replay_name+('_current_actual_counts' if generation == 'corrected02' else '_local_or_historical_counts')] = checked['counts']
        state['rvv_igemm_corrected02_proof_bundle_available'] = (PKG/'proof/reuse-rvv-igemm/corrected02/manifest.json').exists()
        name, passed = run(('rvv-igemm-r58', 'proof/replay_r58_igemm.py', 3,
                           ['--models-dir', str(rd/'models'),
                            '--legacy-replay-dir', str(rd/'rvv-igemm-corrected02')]))
        state['components'][name] = passed
        assert passed
        r58 = json.loads((rd/name/'status.json').read_text())
        assert r58['assumptions_passed'] and not r58['failed']
        state['rvv_igemm_r58_current_actual_counts'] = r58['counts']
        identities()
        state.update(rc=3, diagnostics_passed=True)
        print('PARTIAL rc=3: original counterexamples, C-017b samples, lowering and support passed; body proofs incomplete')
    except Exception as exc:
        state['error'] = repr(exc)
        print(repr(exc), file=sys.stderr)
    finally:
        state['seconds'] = time.monotonic() - tick
        (rd / 'status.json').write_text(json.dumps(state, indent=2) + '\n')
    return state['rc']


if __name__ == '__main__':
    sys.exit(main())
