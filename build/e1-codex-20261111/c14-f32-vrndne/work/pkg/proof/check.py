#!/usr/bin/env python3
"""Fresh complete E1 replay: original bodies, shared contracts, full-domain bridge and C comparator.
This runner never imports QCP's generated Admitted stubs.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

PKG = Path(__file__).resolve().parents[1]
ROOT = Path('/srv/home/yuechunsun/tools/lean')
ENV = ROOT/'.local/qcp/env-exec.sh'
LIB = ROOT/'build/e2e3-workers-20261106/intrinsics-v1.6'
TOOL = ROOT/'tools/rvv_ptr_lower/rvv_ptr_lower.py'


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs', type=int, default=32)
    ap.add_argument('--run-dir', type=Path, required=True)
    args = ap.parse_args()
    assert args.jobs == 32
    rd = args.run_dir.resolve()
    assert not rd.exists() or not any(rd.iterdir()), 'Run directory must be empty.'
    rd.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    status = dict(argv=[sys.executable, *sys.argv], cwd=str(Path.cwd()),
                  run_dir=str(rd), jobs=32, started_utc=datetime.now(timezone.utc).isoformat(),
                  passed=False, partial=True, whole_kernel_verified=False,
                  commands=[], gates={}, pending=[])
    flags = json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
    allowance = ROOT/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt'
    allowed = {line.split('#')[0].strip() for line in allowance.read_text().splitlines()
               if line.split('#')[0].strip()}

    def save():
        status['seconds'] = time.monotonic()-started
        (rd/'status.json').write_text(json.dumps(status, indent=2)+'\n')

    def run(label, argv, seconds=900, memory=17179869184, expected=0):
        cmd = ['timeout', str(seconds), 'prlimit', '--as='+str(memory), '--', *map(str,argv)]
        start = time.monotonic()
        p = subprocess.run(cmd, cwd=PKG, capture_output=True, text=True)
        (rd/(label+'.log')).write_text(p.stdout+p.stderr)
        item = dict(label=label, argv=cmd, cwd=str(PKG), rc=p.returncode,
                    seconds=time.monotonic()-start, timeout_seconds=seconds,
                    memory_bytes=memory)
        status['commands'].append(item)
        if expected is not None and p.returncode != expected:
            raise RuntimeError(f'{label}: rc={p.returncode}; see {rd/(label+".log")}')
        return p

    def assumptions(text):
        names = set(re.findall(r'^([A-Za-z_][\w.]*)\s*:', text, re.M)) - {'Axioms'}
        unknown = names-allowed
        assert not unknown, 'Non-allowlisted assumptions: '+str(sorted(unknown))

    def coqc(label, file, extra=(), seconds=900, expected=0):
        p = run(label, [ENV, *flags, *extra, file], seconds=seconds, expected=expected)
        if p.returncode == 0:
            assumptions(p.stdout+p.stderr)
        return p

    try:
        ledger = json.loads((PKG/'ledger.json').read_text())
        for file, digest in ledger['package_sha256'].items():
            assert sha(PKG/file) == digest, file
        for file, digest in ledger['frozen_sources_sha256'].items():
            assert sha(PKG/file) == digest, 'frozen source: '+file
        status['frozen_sources_sha256'] = ledger['frozen_sources_sha256']
        for file, digest in ledger['dependency_sha256'].items():
            assert sha(file) == digest, file
        assert sha(LIB/'SHA256SUMS') == 'c7b58c173bf6c367f28de348731e5244a2b9bb4300f4c2efdf711357698c843f'
        status['gates']['identity'] = True
        print('identity passed', flush=True)
        # Fresh, pinned library compilation, followed by the local numerical lemmas.
        rv = rd/'coq/VektoRvv'
        own = rd/'coq/C14'
        strat = rd/'coq/C14Strategies'
        neonlib = rd/'coq/NeonLib'
        neonstrat = rd/'coq/C14NeonStrategies'
        for d in [rv, own, strat, neonlib, neonstrat]:
            d.mkdir(parents=True)
        for name in ['RvvModel', 'RvvNan']:
            shutil.copyfile(LIB/f'rvv/{name}.v', rv/f'{name}.v')
        for src in (PKG/'proof/coq').glob('*.v'):
            shutil.copyfile(src, own/src.name)
        base = ['-Q', rv, 'VektoRvv', '-Q', own, 'C14', '-Q', strat, 'C14Strategies',
                '-Q', neonlib, 'NeonLib', '-Q', neonstrat, 'C14NeonStrategies']
        for name in ['RvvModel', 'RvvNan']:
            coqc('lib-'+name, rv/f'{name}.v', base)
        for name in ['NeonLib', 'NeonLibFacts', 'NeonLibLengths', 'NeonLibV16Facts']:
            shutil.copyfile(LIB/f'neon/{name}.v', neonlib/f'{name}.v')
            coqc('lib-'+name, neonlib/f'{name}.v', base)
        for layer in [['MagicReal', 'RneDivision', 'RvvLane', 'NeonLane', 'SpecMemory'],
                      ['MagicBinary', 'ConversionBinary', 'RvvMask', 'RvvLists', 'BitsBridge', 'NeonLists', 'NeonMemory'],
                      ['CoreBridge', 'RvvMemory', 'MagicSwap'], ['NeonArithmetic'], ['LaneBridge'], ['Observation'], ['Witness']]:
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                list(pool.map(lambda name: coqc('coq-'+name, own/f'{name}.v', base), layer))
        status['gates']['numeric_lemmas'] = True
        print('numeric lemmas passed', flush=True)
        # Both approved lowering paths. NEON shim contains declarations, not local intrinsic contracts.
        nr, rr = rd/'lower-neon', rd/'lower-rvv'
        nr.mkdir()
        run('neon-cpp', ['gcc', '-E', '-P', '-CC', '-nostdinc',
                        PKG/'contracts/neon_unit.c', '-o', nr/'unit.i'])
        run('lower-neon', ['python3', TOOL, nr/'unit.i', '--isa', 'neon', '--preprocessed',
            '--config', ROOT/'tools/rvv_ptr_lower/config-neon-xc.json', '--entry', 'test_neon', '--out-dir', nr])
        run('lower-rvv', ['python3', TOOL, PKG/'impl/f32-vrndne.Bopt-rvv.c', '--isa', 'rvv',
                         '--entry', 'test_rvv', '--out-dir', rr])
        for path in [nr/'unit.lowering.json', rr/'f32-vrndne.Bopt-rvv.lowering.json']:
            assert not json.loads(path.read_text()).get('rejections')
        status['gates']['lowering'] = True
        run('originals-lowered-difftest', ['python3', PKG/'difftest/run_originals.py',
                                         rd/'difftest', nr, rr], seconds=900, memory=34359738368)
        ds = json.loads((rd/'difftest/status.json').read_text())
        assert ds['regression_passed'] and ds['scenarios'] == 22 and ds['comparator_original_body_executed'] and ds['spec_witness_passed']
        status['gates']['originals_and_generated_copy_difftest'] = True
        print('22 configuration regression passed', flush=True)
        # Strategy rules are regenerated, then proved (not assumed).
        run('strategy-generate', [ENV, 'StrategyCheck', '--arch=64', '--endian=little', '--no-exec-info',
            '--input-file='+str(PKG/'proof/strategies/c14_array.strategies'),
            '--coq-output-dir='+str(strat), '--coq-logic-path=C14Strategies'])
        shutil.copyfile(PKG/'proof/coq/Strategies/c14_array_strategy_proof.v', strat/'c14_array_strategy_proof.v')
        for name in ['c14_array_strategy_goal', 'c14_array_strategy_proof']:
            coqc(name, strat/f'{name}.v', base)
        run('compare-strategy-generate', [ENV, 'StrategyCheck', '--arch=64', '--endian=little', '--no-exec-info',
            '--input-file='+str(PKG/'proof/strategies/c14_compare_array.strategies'),
            '--coq-output-dir='+str(strat), '--coq-logic-path=C14Strategies'])
        shutil.copyfile(PKG/'proof/coq/Strategies/c14_compare_array_strategy_proof.v', strat/'c14_compare_array_strategy_proof.v')
        for name in ['c14_compare_array_strategy_goal', 'c14_compare_array_strategy_proof']:
            coqc(name, strat/f'{name}.v', base)
        run('neon-strategy-generate', [ENV, 'StrategyCheck', '--arch=64', '--endian=little', '--no-exec-info',
            '--input-file='+str(LIB/'neon/strategies/neon_array.strategies'),
            '--coq-output-dir='+str(neonstrat), '--coq-logic-path=C14NeonStrategies'])
        text=(LIB/'neon/strategies/neon_array_strategy_proof.v').read_text()
        (neonstrat/'neon_array_strategy_proof.v').write_text(text.replace('From neon_array Require Import', 'From C14NeonStrategies Require Import'))
        for name in ['neon_array_strategy_goal', 'neon_array_strategy_proof']:
            coqc(name, neonstrat/f'{name}.v', base)
        checks = ['Require C14.MagicReal C14.MagicBinary C14.RneDivision C14.ConversionBinary C14.RvvLane C14.RvvMask C14.RvvLists C14.RvvMemory C14.CoreBridge.',
                  'Require C14Strategies.c14_array_strategy_proof C14Strategies.c14_compare_array_strategy_proof C14NeonStrategies.neon_array_strategy_proof.',
                  'Require C14.BitsBridge C14.MagicSwap C14.NeonArithmetic C14.NeonLane C14.NeonLists C14.NeonMemory C14.LaneBridge C14.Observation C14.SpecMemory C14.Witness.']
        targets = {'MagicReal':['magic_add_sub_real'], 'MagicBinary':['binary32_magic_add_sub'],
            'RneDivision':['finite_f2z_rne_real'], 'ConversionBinary':['finite_conversion_roundtrip'],
            'CoreBridge':['finite_rounding_core_equivalence'], 'RvvLane':['rvv_pipeline_active'],
            'RvvMask':['rnd_mask_threshold','rvv_nan_passthrough'],
            'RvvLists':['rnd_values_append','rvv_block_values','rnd_values_prefix','vsl_app_small'],
            'RvvMemory':['join_input_prefix','advance_input_prefix','join_output_prefix'],
            'BitsBridge':['decode32_view','small_code_finite_real','restore_bits_view'],
            'MagicSwap':['binary32_magic_add_sub_swap'], 'NeonArithmetic':['neon_magic_bits_correct'],
            'NeonLists':['neon_block_chunk','neon_block_chunk_slice','neon_values_append'],
            'NeonMemory':['input_to_mixed','mixed_to_input','merge_output','aligned_tail_cases'],
            'LaneBridge':['all_binary32_lane_equivalence'], 'Observation':['neon_rvv_outputs_related','comparison_result_related'],
            'SpecMemory':['restore_read','expose_read'], 'Witness':['spec_witness']}
        checks += [f'Print Assumptions C14.{m}.{n}.' for m,ns in targets.items() for n in ns]
        checks += [f'Print Assumptions C14Strategies.c14_array_strategy_proof.c14_array_strategy{i}_correctness.' for i in range(1,12)]
        checks += [f'Print Assumptions C14Strategies.c14_compare_array_strategy_proof.c14_compare_array_strategy{i}_correctness.' for i in range(1,5)]
        checks += [f'Print Assumptions C14NeonStrategies.neon_array_strategy_proof.neon_array_strategy{i}_correctness.' for i in range(1,11)]
        (own/'Assumptions.v').write_text('\n'.join(checks)+'\n')
        coqc('all-numeric-strategy-assumptions', own/'Assumptions.v', base)
        status['gates']['strategy_proofs_and_assumptions'] = True
        print('strategy proofs passed', flush=True)

        def generate(vlen):
            unit = rd/f'rvv{vlen}'
            run(f'unit-{vlen}', ['python3', PKG/'proof/gen_rvv_unit.py', vlen,
                                rr/'f32-vrndne.Bopt-rvv.lowered.c', unit])
            layout_flags = ['-Q', unit/'layout', 'C14Layout'+str(vlen)]
            coqc(f'layout-{vlen}', unit/'layout/Layout.v', [*base, *layout_flags])
            (unit/'flat').mkdir()
            run(f'cpp-{vlen}', ['gcc', '-E', '-P', '-CC', '-nostdinc', unit/'kernel.c',
                               '-o', unit/'flat/kernel.c'])
            output = unit/'qcp'
            run(f'qcp-{vlen}', [ENV, 'qcp', '--arch=64', '--endian=little', '--no-float-finite-vc',
                '--no-exec-info', '--input-file='+str(unit/'flat/kernel.c'),
                '--coq-output-dir='+str(output), '--coq-logic-path=C14Rvv'+str(vlen),
                '-slp', PKG/'proof/strategies', 'C14Strategies'], memory=103079215104)
            scan = run(f'b1-{vlen}', ['python3', PKG/'tools/scan_goal.py',
                                    output/'kernel_goal.v'])
            assert re.search(r'[1-9][0-9]* VCs, [1-9][0-9]* LHS', scan.stdout)
            assert '0 VCs with duplicate-address LHS' in scan.stdout
            coqc(f'goal-type-{vlen}', output/'kernel_goal.v',
                 [*base, *layout_flags, '-Q', output, 'C14Rvv'+str(vlen)])
            return vlen
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(generate, [128,256,512]))
        status['gates']['rvv_all_vlen_symbolic_execution_and_goal_typing'] = True
        status['rvv_vc_attempts'] = {}
        rvv_complete = True
        for vlen in [128,256,512]:
            run(f'vc-proofs-{vlen}', ['python3', PKG/'proof/prove_rvv_vcs.py',
                '--jobs', args.jobs, '--run-dir', rd, '--vlen', vlen],
                seconds=3600, expected=3)
            vc_status = json.loads((rd/f'rvv{vlen}/proofs/status.json').read_text())
            status['rvv_vc_attempts'][str(vlen)] = {k:vc_status[k] for k in ['total','proved','partial']}
            status['rvv_vc_attempts'][str(vlen)]['rvv_body_verified'] = vc_status.get('rvv_body_verified',False)
            rvv_complete = rvv_complete and vc_status.get('rvv_body_verified',False)
            print(f'RVV {vlen}: '+str(status['rvv_vc_attempts'][str(vlen)]), flush=True)
        status['gates']['rvv_complete_body'] = rvv_complete
        # Full NEON body, using the shared mixed-memory load and proved strategies.
        nu=rd/'neon'
        run('unit-neon',['python3',PKG/'proof/gen_neon_unit.py',nr/'unit.normalized.c',nu])
        nflags=[*base,'-Q',nu/'layout','C14NeonLayout','-Q',nu/'qcp','C14Neon']
        coqc('neon-layout',nu/'layout/Layout.v', [*base,'-Q',nu/'layout','C14NeonLayout'])
        (nu/'flat').mkdir()
        run('neon-unit-cpp',['gcc','-E','-P','-CC','-nostdinc',nu/'kernel.c','-o',nu/'flat/kernel.c'])
        run('qcp-neon',[ENV,'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info',
            '--input-file='+str(nu/'flat/kernel.c'),'--coq-output-dir='+str(nu/'qcp'),'--coq-logic-path=C14Neon',
            '-slp',PKG/'proof/strategies','C14Strategies','-slp',LIB/'neon/strategies','C14NeonStrategies'],memory=103079215104)
        scan=run('b1-neon',['python3',PKG/'tools/scan_goal.py',nu/'qcp/kernel_goal.v'])
        assert re.search(r'[1-9][0-9]* VCs, [1-9][0-9]* LHS',scan.stdout) and '0 VCs with duplicate-address LHS' in scan.stdout
        coqc('goal-type-neon',nu/'qcp/kernel_goal.v',nflags)
        run('vc-proofs-neon',['python3',PKG/'proof/prove_neon_vcs.py','--jobs',args.jobs,'--run-dir',rd],seconds=3600,expected=3)
        ns=json.loads((nu/'proofs/status.json').read_text())
        status['gates']['neon_complete_body']=ns.get('neon_body_verified',False)
        print('NEON: '+str({k:ns[k] for k in ['total','proved']}),flush=True)
        status['gates']['all_binary32_lane_bridge']=True
        # The C comparator and the common caller are re-generated for each VLEN.
        def gen_spec(v):
            unit=rd/f'spec{v}'
            run(f'unit-spec-{v}',['python3',PKG/'proof/gen_spec_unit.py',v,nu/'kernel.c',rd/f'rvv{v}/kernel.c',unit])
            (unit/'flat').mkdir()
            run(f'cpp-spec-{v}',['gcc','-E','-P','-CC','-nostdinc',unit/'kernel.c','-o',unit/'flat/kernel.c'])
            run(f'qcp-spec-{v}',[ENV,'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info',
                '--input-file='+str(unit/'flat/kernel.c'),'--coq-output-dir='+str(unit/'qcp'),
                '--coq-logic-path=C14Spec'+str(v),'-slp',PKG/'proof/strategies','C14Strategies'],memory=103079215104)
            scan=run(f'b1-spec-{v}',['python3',PKG/'tools/scan_goal.py',unit/'qcp/kernel_goal.v'])
            assert re.search(r'[1-9][0-9]* VCs, [1-9][0-9]* LHS',scan.stdout) and '0 VCs with duplicate-address LHS' in scan.stdout
            coqc(f'goal-type-spec-{v}',unit/'qcp/kernel_goal.v',[*base,'-Q',unit/'qcp','C14Spec'+str(v)])
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:list(pool.map(gen_spec,[128,256,512]))
        spec_ok=True
        for v in [128,256,512]:
            run(f'vc-proofs-spec-{v}',['python3',PKG/'proof/prove_spec_vcs.py','--jobs',args.jobs,'--run-dir',rd,'--vlen',v],seconds=3600,expected=3)
            ss=json.loads((rd/f'spec{v}/proofs/status.json').read_text())
            spec_ok=spec_ok and ss.get('spec_body_verified',False)
            print(f'SPEC {v}: '+str({k:ss[k] for k in ['total','proved']}),flush=True)
        status['gates']['comparator_and_spec_all_vlen']=spec_ok
        run('contract-equality-mutations',['python3',PKG/'proof/contract_gate.py',rd])
        status['gates']['contract_equality_and_mutations']=True
        run('intrinsic-difftest',['python3',PKG/'difftest/intrinsics.py',rd/'intrinsic-difftest',rd],seconds=7100,memory=103079215104)
        ids=json.loads((rd/'intrinsic-difftest/status.json').read_text())
        status['gates']['complete_intrinsic_difftest']=ids['passed'] and ids['checked_model_files']==44
        status['gates']['spec_nonempty_witness']=True
        status['pending']=[name for name,passed in status['gates'].items() if not passed]
        assert not status['pending'],status['pending']
        status.update(rc=0,passed=True,partial=False,whole_kernel_verified=True)
    except Exception as error:
        status['rc'] = 1
        status['error'] = str(error)
    finally:
        save()
    print(json.dumps({k: status[k] for k in ['rc','passed','partial','whole_kernel_verified','seconds']}), flush=True)
    return status['rc']


if __name__ == '__main__':
    sys.exit(main())
