#!/usr/bin/env python3
"""Fresh complete C-level QCP gate for the approved repaired maxpool pair.
Original inequivalence is retained. Partial or failed runs never return zero.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time

PKG = Path(__file__).resolve().parents[1]


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs', type=int, default=32)
    ap.add_argument('--run-dir', type=Path, required=True)
    args = ap.parse_args()
    assert args.jobs == 32
    rd = args.run_dir.resolve()
    assert PKG in rd.parents, 'Run directory must be inside pkg/ (nested runners enforce this).'
    assert not rd.exists() or not any(rd.iterdir()), 'Require an empty run directory.'
    rd.mkdir(parents=True, exist_ok=True)
    ledger = __import__('paths').ledger(PKG)
    s = dict(started_utc=datetime.now(timezone.utc).isoformat(), entrypoint_argv=[sys.executable, *sys.argv],
             package=str(PKG), run_directory=str(rd), jobs=args.jobs, commands=[], gates={},
             passed=False, partial=True, whole_kernel_verified=False, blocked=[])

    def execute(label, cmd, expected=0, timeout=120):
        t = time.monotonic()
        try:
            p = subprocess.run(list(map(str, cmd)), cwd=PKG, capture_output=True, text=True, timeout=timeout)
            rc, out, err = p.returncode, p.stdout, p.stderr
        except subprocess.TimeoutExpired as e:
            rc, out, err = 124, (e.stdout or b'').decode(), (e.stderr or b'').decode()
        (rd / (label + '.stdout')).write_text(out)
        (rd / (label + '.stderr')).write_text(err)
        s['commands'].append(dict(label=label, argv=list(map(str, cmd)), cwd=str(PKG), returncode=rc,
            expected_returncode=expected, timeout_seconds=timeout, seconds=time.monotonic() - t))
        assert rc == expected, label + ': ' + (out + err)[-2000:]
        return out + err

    try:
        for n, h in {**ledger['source_sha256'], **ledger['variant_sha256']}.items():
            assert sha(PKG / n) == h, n
        lib = Path(ledger['library']['path'])
        assert sha(lib / 'SHA256SUMS') == ledger['library']['SHA256SUMS_sha256']
        release={line.split()[1].removeprefix('./'):line.split()[0] for line in (lib/'SHA256SUMS').read_text().splitlines() if line.strip()}
        for n, h in ledger['library']['files'].items():
            assert release[n]==h and sha(lib/n)==h,n
        assert 'rvv_ptr_lower 1.19.0' in Path(ledger['pinned_tools']['rule_tool']['path']).read_text()
        for n, item in ledger['pinned_tools'].items(): assert sha(item['path']) == item['sha256'], n
        for n,h in ledger['tool_freeze_recovery']['frozen_files'].items():assert sha(PKG/n)==h,n
        assert sha(PKG/'proof/assumptions-allowlist.txt')==ledger['assumptions_allowlist_sha256']
        s['gates']['identities_and_pins'] = True
        for folder in ['proof','spec','count']:
            for src in (PKG/folder).rglob('*.v'):
                assert not re.search(r'\btimeout\s+\d+',src.read_text()),src
        s['gates']['no_tactic_level_timeout'] = True
        from approved_variant import check_a
        assert check_a(PKG)
        s['gates']['signed_alpha_patch_hash_and_fuzz_zero'] = True
        b = (PKG / 'impl/f32-maxpool.Bopt-rvv.c').read_text()
        assert not any('Bopt_fixed' in f.name or 'nan_correction' in f.name for f in (PKG/'variants').iterdir())
        s['gates']['original_Bopt_no_repair'] = True
        needed = set(re.findall(r'\b(__riscv_\w+)\s*\(', b))
        for v in [128, 256, 512]:
            hdr = (lib / ('rvv/rvv_contracts_vlen%d.h' % v)).read_text()
            for name in needed:
                wrapper = name if name.startswith('__riscv_vsetvl_') else name.replace('__riscv_', 'qcp_p_')
                assert re.search(r'\b' + wrapper + r'\s*\(', hdr), (v, name)
        s['gates']['unified_intrinsic_coverage'] = True
        py = ledger['pinned_tools']['python']['path']
        # Each component exits 3 on completed partial verification.
        execute('original-cex', [py, PKG / 'cex/run.py', '--jobs', '32', '--run-dir', rd / 'original-cex'], 3, 600)
        s['gates']['fresh_original_cex'] = True
        execute('variant-difftest', [py, PKG / 'proof/variant_difftest.py', '--jobs', '32', '--run-dir', rd / 'variant-difftest'], 3, 600)
        s['gates']['fresh_variant_body_difftest'] = True
        execute('lowered-body-difftest', [py, PKG/'proof/lowered_difftest.py', '--jobs', '32',
            '--run-dir', rd/'lowered-difftest', '--reference', rd/'variant-difftest'], 3, 900)
        s['gates']['fresh_rule_output_and_generated_copy_body_difftest'] = True
        execute('count-component', [py, PKG / 'count/run.py', '--jobs', '32', '--run-dir', rd / 'count'], 3, 600)
        s['gates']['count_component'] = True
        execute('large-original-cex', [py, PKG / 'count/large_run.py', '--jobs', '32', '--run-dir', rd / 'large-count', '--timeout', '900'], 3, 1200)
        s['gates']['fresh_large_count_cex'] = True
        import model_check, c031_check, caller_check
        model_run = rd / 'model'
        s['model'] = model_check.run(PKG, model_run, ledger, args.jobs)
        s['gates']['fresh_model_dependencies'] = s['model']['model_component_passed']
        # Code/contract analysis only; no native memory-range experiment.
        import tail_check
        s['output_tail'] = tail_check.run(PKG, rd / 'output-tail', ledger)
        s['gates']['v15_strategy_soundness_recompiled'] = s['output_tail']['strategy_proof_compiled']
        s['gates']['defined_prefix_slice_VC_Correct'] = s['output_tail']['defined_prefix_slice_VC_Correct_fields'] == 9
        s['gates']['mixed_output_frame_10_fields'] = s['output_tail']['mixed_state_covered'] and s['output_tail']['mixed_VC_Correct_fields'] == 10
        assert ledger['C031']['tag']=='VEKTO-C-031' and not ledger['C031']['B_uintptr_address_patch_adopted']
        s['address_domain'] = c031_check.run(PKG, rd / 'address-domain', ledger, model_run)
        s['gates']['C031_positive_address_VCs'] = s['address_domain']['address_slices_verified']
        s['public_caller'] = [caller_check.run(PKG,rd/('public-caller-'+str(v)),ledger,model_run,vlen=v) for v in [128,256,512]]
        s['gates']['public_caller_eighteen_fields_all_three_VLEN_relative_to_kernel_contracts'] = all(x['caller_body_verified_with_contracts'] for x in s['public_caller'])
        execute('main-kernel-VC-generation',[py,PKG/'proof/kernel_prepare.py','--execute','--jobs','32',
            '--run-dir',rd/'main-kernels'],3,600)
        prep=json.loads((rd/'main-kernels/status.json').read_text())
        assert len(prep['units'])==4 and all(u['contract_exact']and u['body_tokens_unchanged']for u in prep['units'])
        s['gates']['actual_main_bodies_VCs_generated_four_profiles']=True
        execute('main-contract-equality-and-mutations',[py,PKG/'proof/kernel_contract_audit.py','--jobs','32',
            '--run-dir',rd/'main-contracts','--neon-run',rd/'main-kernels','--rvv-run',rd/'main-kernels'],3,120)
        s['gates']['canonical_main_and_library_contracts_and_mutation_checks']=json.loads((rd/'main-contracts/status.json').read_text())['audit_passed']
        import kernel_check,intrinsic_check,witness_check
        s['main_bodies']=kernel_check.run(PKG,rd/'main-body-proofs',ledger,rd/'main-kernels',model_run,args.jobs)
        s['gates']['complete_main_VC_Correct_385_plus_82_each_VLEN']=s['main_bodies']['main_bodies_verified']
        s['intrinsic_differential']=intrinsic_check.run(PKG,rd/'intrinsic-differential',ledger,args.jobs)
        s['gates']['fresh_used_intrinsics_hardware_and_Coq_checks']=s['intrinsic_differential']['intrinsics_checked']
        s['witness']=witness_check.run(PKG,rd/'witness',ledger,model_run)
        s['gates']['concrete_nonempty_call_geometry_and_native_calls']=s['witness']['nonempty_pure_call_geometry']
        assert ledger['compiler_flags']==['-fno-fast-math','-ffp-contract=off']
        import os
        native_statuses=[rd/'original-cex/status.json',rd/'variant-difftest/status.json',rd/'lowered-difftest/native/status.json',rd/'count/status.json',rd/'large-count/status.json',rd/'intrinsic-differential/status.json']
        checked_compiles=0
        for sp in native_statuses:
            assert sp.is_file(),sp
            for rec in json.loads(sp.read_text())['commands']:
                av=rec.get('argv',rec.get('command',[]))
                if av and Path(av[0]).name=='zig'and 'cc'in av:
                    assert all(f in av for f in ledger['compiler_flags']),(sp,av)
                    checked_compiles+=1
        assert checked_compiles>=10
        s['gates']['native_compiler_flags_match_ledger']=True;s['checked_native_compile_commands']=checked_compiles
        # Canonical caller contracts link to both freshly checked complete main bodies.
        # Original Bopt has no ordinary correction helper.
        assert all(x['caller_body_verified_with_contracts']for x in s['public_caller'])
        s['gates']['actual_main_and_ordinary_callee_and_public_caller_closure']=True

        goals = [rd/'output-tail/OutputTail/tail_goal.v',rd/'output-tail/OutputTail/mixed_goal.v',
            rd/'address-domain/AddressC031/address_c031_goal.v',
            *(rd/('public-caller-'+str(v))/'PublicSpec/spec_goal.v' for v in [128,256,512])] + sorted((rd/'main-kernels').glob('*/goals/kernel_goal.v'))
        assert len(goals) == 10
        b1 = execute('B1-scan-generated-goals', [py, ledger['pinned_tools']['B1_scan']['path'], *goals])
        assert re.search(r'TOTAL: \d+ VCs, \d+ LHS atoms examined, 0 VCs with duplicate-address LHS in 10 files', b1)
        s['gates']['B1_scanner_no_suspects_in_generated_slices'] = True
        s['B1_scope'] = 'Textual points-to/struct-undef scan of 10 fresh main/slice/caller goals; array/user predicates are outside scanner coverage.'
        assert all(s['gates'].values())
        s.update(passed=True,partial=False,whole_kernel_verified=True,blocked=[],standalone_exit_code=0)
        s['proof_boundary']='C-level QCP partial correctness relative to pinned unified intrinsic contracts, lowering rules, standard allowlist, and explicit C018/C031 and compiler premises; not a machine-ISA refinement or new termination proof.'
        print('PASS: original inequivalence replayed; C017 A_fixed/original Bopt complete main/caller closure at VLEN128/256/512. rc=0.')
        return 0
    except Exception as e:
        s.update(error=repr(e), standalone_exit_code=1)
        print('FAILED:', str(e))
        return 1
    finally:
        s['finished_utc'] = datetime.now(timezone.utc).isoformat()
        (rd / 'status.json').write_text(json.dumps(s, ensure_ascii=False, indent=2) + '\n')


if __name__ == '__main__':
    raise SystemExit(main())
