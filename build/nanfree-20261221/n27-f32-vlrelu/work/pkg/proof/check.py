#!/usr/bin/env python3
"""Fresh c27 replay. Debug stages return 3; only a complete audited replay returns 0."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
import time
import traceback

PKG=Path(__file__).resolve().parents[1]
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def find_repo(explicit):
    if explicit:return Path(explicit).resolve()
    if os.environ.get('VEKTO_REPO'):return Path(os.environ['VEKTO_REPO']).resolve()
    for p in [PKG,*PKG.parents,Path.cwd(),*Path.cwd().parents]:
        if (p/'.local/qcp/env-exec.sh').is_file() and (p/'.local/qcp/runtime/coq-flags.json').is_file():return p
    raise RuntimeError('Set VEKTO_REPO or --repo to the configured external toolchain repository')
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--jobs',type=int,default=32)
    ap.add_argument('--repo','--repo-root',dest='repo',type=Path);ap.add_argument('--arm-root',type=Path,default=Path('/scratch/meridian/88/tools/armtools'));ap.add_argument('--qemu72-dir',type=Path,default=Path('/scratch/meridian/88/tools/lean/build/nanfree-20261221/shared/qemu-7.2'));ap.add_argument('--stage',choices=['front','proofs','full'],default='full')
    a=ap.parse_args();assert a.jobs>0
    if a.stage=='full':assert a.jobs==32,'complete replays require --jobs 32'
    rd=a.run_dir.resolve();assert not rd.exists() or not any(rd.iterdir()),'run-dir must be empty'
    rd.mkdir(parents=True,exist_ok=True);repo=find_repo(a.repo);qh=repo/'.local/qcp';isa=a.arm_root.resolve();q72=a.qemu72_dir.resolve()
    # nanfree/a13: rvv_ptr_lower resolves zig through repo-relative config paths; give it a symlink root pointing at armtools.
    SH=rd/'toolroot';(SH/'research/sol-pipeline-comparison-20261030/tools').mkdir(parents=True)
    for _n in ['ziglang','qemu-11.1.3-dl']:(SH/'research/sol-pipeline-comparison-20261030/tools'/_n).symlink_to(isa/_n)
    os.environ.update(PYTHONDONTWRITEBYTECODE='1',RVV_PTR_LOWER_REPO=str(SH),
        ZIG_GLOBAL_CACHE_DIR=str(rd/'zig-global-cache'),ZIG_LOCAL_CACHE_DIR=str(rd/'zig-local-cache'))
    st={'argv':[sys.executable,*sys.argv],'cwd':str(Path.cwd()),'jobs':a.jobs,'stage':a.stage,
        'partial':True,'whole_kernel_verified':False,'passed':False,'commands':[],'gates':{},'rc':None}
    start=time.monotonic()
    def save():
        st['seconds']=time.monotonic()-start
        (rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
    def run(label,cmd,seconds=900,memory=8589934592,expected=0):
        cmd=['timeout',str(seconds),'prlimit','--as='+str(memory),'--',*map(str,cmd)]
        t=time.monotonic()
        with (rd/(label+'.log')).open('w') as log:p=subprocess.run(cmd,cwd=rd,stdout=log,stderr=subprocess.STDOUT)
        st['commands'].append({'label':label,'argv':cmd,'cwd':str(rd),'rc':p.returncode,
            'seconds':time.monotonic()-t,'timeout_seconds':seconds,'memory_bytes':memory,
            'child_usage':list(resource.getrusage(resource.RUSAGE_CHILDREN))})
        save()
        if p.returncode!=expected:raise RuntimeError(f'{label}: rc={p.returncode}, expected {expected}')
    def gate(name):st['gates'][name]=True;save();print(name+' passed',flush=True)
    def qcp(label,unit,ns,neon=False):
        (unit/'flat').mkdir()
        run(label+'-cpp',['gcc','-E','-P','-CC','-nostdinc',unit/'kernel.c','-o',unit/'flat/kernel.c'])
        cmd=[qh/'env-exec.sh','qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info',
            '--input-file='+str(unit/'flat/kernel.c'),'--coq-output-dir='+str(unit/'qcp'),'--coq-logic-path='+ns,
            '-slp',PKG/'proof/strategies','C14Strategies']
        if neon:cmd+=['-slp',PKG/'contracts/neon/strategies','neon_array']
        run(label+'-qcp',cmd,memory=68719476736)
        run(label+'-b1',[sys.executable,PKG/'tools/scan_goal.py',unit/'qcp/kernel_goal.v'])
    try:
        ledger=json.loads((PKG/'ledger.json').read_text())
        for group in ['package_sha256','frozen_sources_sha256','library_files_sha256','tool_vendor_sha256']:
            assert ledger.get(group), 'missing pin group: '+group
            for name,h in ledger[group].items():assert sha(PKG/name)==h,'package pin mismatch: '+name
        for name,h in ledger['external_tool_sha256'].items():
            p=Path(name) if name.startswith('/') else repo/name
            assert sha(p)==h,'external tool pin mismatch: '+name
        for name,h in ledger['armtools_sha256'].items():assert sha(isa/name)==h,'armtools pin mismatch: '+name
        for name,h in (ledger['qemu72_sha256'].items() if a.stage=='full' else []):
            assert (q72/name).is_file(),'QEMU 7.2 binary missing (supervisor archive copy not ready): '+str(q72/name)
            assert sha(q72/name)==h,'QEMU 7.2 pin mismatch: '+name
        for name,h in ledger['library_identity'].items():assert sha(PKG/'contracts'/name)==h
        for p in (PKG/'spec').glob('*.v'):
            text=re.sub(r'\(\*.*?\*\)','',p.read_text(),flags=re.S)
            assert not re.search(r'\b(?:Admitted|Axiom|Parameter|admit)\b|addr_of_arrow_field_inv|\btimeout\s+\d',text),str(p)
        for p in (PKG/'proof/manual').glob('*.inc'):
            assert not re.search(r'\b(?:Admitted|Axiom|Parameter|admit)\b|addr_of_arrow_field_inv|\btimeout\s+\d',p.read_text()),str(p)
        gate('identity_and_no_new_axioms')
        tool=PKG/'tools-vendor/rvv_ptr_lower/rvv_ptr_lower.py'
        nr=rd/'lower-neon';rr=rd/'lower-rvv';nr.mkdir()
        run('neon-parser-cpp',['gcc','-E','-P','-CC','-nostdinc',PKG/'proof/neon_parse.c','-o',nr/'unit.i'])
        run('neon-lower',[sys.executable,tool,nr/'unit.i','--isa','neon','--preprocessed',
            '--config',PKG/'tools-vendor/rvv_ptr_lower/config-neon-xc.json','--entry','test_neon','--out-dir',nr])
        cfg=json.loads((PKG/'tools-vendor/rvv_ptr_lower/config.json').read_text())
        parse_paths={'clang':[str(isa/'ziglang/zig'),'clang'],'clang_resource_include':str(isa/'ziglang/lib/include'),
            'libc_includes':[str(isa/'ziglang/lib/libc/include'/d) for d in ['riscv64-linux-musl','generic-musl','any-linux-any']],
            'user_includes':[],'profiles':{'xnn':['stdint.h','stddef.h','assert.h','riscv_vector.h',str(PKG/'proof/native_prelude.h')]},'profile_order':['xnn']}
        cfg.update(parse_paths);cfg['isa']['rvv'].update(parse_paths)
        config=rd/'rvv-tool-config.json';config.write_text(json.dumps(cfg,indent=2)+'\n')
        run('rvv-lower',[sys.executable,tool,PKG/'impl/f32-vlrelu.Bopt-rvv.c','--isa','rvv','--entry','test_rvv',
            '--config',config,'--out-dir',rr])
        nsource=nr/'unit.normalized.c';rsource=rr/'f32-vlrelu.Bopt-rvv.lowered.c'
        for p in [nr/'unit.lowering.json',rr/'f32-vlrelu.Bopt-rvv.lowering.json']:
            assert not json.loads(p.read_text()).get('rejections')
        run('neon-unit',[sys.executable,PKG/'proof/gen_units.py','neon',nsource,rd/'neon'])
        qcp('neon',rd/'neon','C27Neon',True)
        for v in [128,256,512]:
            run('rvv-unit-'+str(v),[sys.executable,PKG/'proof/gen_units.py','rvv',rsource,rd/f'rvv{v}',v])
            qcp('rvv'+str(v),rd/f'rvv{v}','C27Rvv'+str(v))
            run('spec-unit-'+str(v),[sys.executable,PKG/'proof/gen_spec.py','--neon',rd/'neon/kernel.c','--rvv',rd/f'rvv{v}/kernel.c','--vlen',v,'--out',rd/f'spec{v}'])
            qcp('spec'+str(v),rd/f'spec{v}','C27Spec'+str(v))
        run('contract-gate',[sys.executable,PKG/'proof/contract_gate.py','--run-dir',rd])
        gate('all_vlen_frontend_b1_contracts_and_mutations')
        if a.stage=='front':st['rc']=3;return 3
        run('base-models',[sys.executable,PKG/'proof/compile_base.py','--qcp-home',qh,'--run-dir',rd/'base','--jobs',a.jobs],
            seconds=3600,memory=68719476736,expected=3)
        strat=rd/'strategies';strat.mkdir()
        run('strategy-generate',[qh/'env-exec.sh','StrategyCheck','--arch=64','--endian=little','--no-exec-info',
            '--input-file='+str(PKG/'proof/strategies/c14_array.strategies'),'--coq-output-dir='+str(strat),'--coq-logic-path=C14Strategies'],memory=68719476736)
        import shutil
        shutil.copyfile(PKG/'proof/strategies/c14_array_strategy_proof.v',strat/'c14_array_strategy_proof.v')
        run('strategy-generate-compare',[qh/'env-exec.sh','StrategyCheck','--arch=64','--endian=little','--no-exec-info',
            '--input-file='+str(PKG/'proof/strategies/c27_compare_array.strategies'),'--coq-output-dir='+str(strat),'--coq-logic-path=C14Strategies'],memory=68719476736)
        shutil.copyfile(PKG/'proof/strategies/c27_compare_array_strategy_proof.v',strat/'c27_compare_array_strategy_proof.v')
        flags=json.loads((qh/'runtime/coq-flags.json').read_text())['flags']
        extra=[x for ns in ['VektoRvv','NeonLib','C27'] for x in ['-Q',str(rd/'base'/ns),ns]]+['-Q',str(strat),'C14Strategies']
        for name in ['c14_array_strategy_goal','c14_array_strategy_proof','c27_compare_array_strategy_goal','c27_compare_array_strategy_proof']:
            run('strategy-'+name,[qh/'env-exec.sh',*flags,*extra,strat/(name+'.v')],memory=34359738368)
        for unit,ns in [('neon','C27Neon')]+[(f'rvv{v}','C27Rvv'+str(v)) for v in [128,256,512]]+[(f'spec{v}','C27Spec'+str(v)) for v in [128,256,512]]:
            run('prove-'+unit,[sys.executable,PKG/'proof/try_vcs.py','--qcp-home',qh,'--base',rd/'base','--strategies',strat,
                '--unit',rd/unit,'--out',rd/(unit+'-proofs'),'--namespace',ns,'--jobs',a.jobs,'--seconds',900,'--finalize'],
                seconds=7100,memory=68719476736,expected=3)
            status=json.loads((rd/(unit+'-proofs/status.json')).read_text())
            assert status.get('body_verified'),unit+' has unproved obligations'
        gate('all_bodies_composition_and_assumptions')
        if a.stage=='proofs':st['rc']=3;return 3
        run('original-lowered-difftest',[sys.executable,PKG/'difftest/run.py','--run-dir',rd/'difftest','--isa-tools',isa,'--qemu72-dir',q72,
            '--lower-neon',nsource,'--lower-rvv',rsource],seconds=1800)
        ds=json.loads((rd/'difftest/status.json').read_text())
        assert ds['original_lowered_bit_exact'] and ds['generated_copy_body_executed'] and ds['qemu_versions']==['72','11']
        for d in ds['comparisons'].values():assert d['mismatches_other_than_both_nan']==0 and d['bit_mismatches']>0
        for c in ds['commands']:
            if 'cc' in c['argv']:assert all(f in c['argv'] for f in ledger['compile_flags'])
        run('original-counterexample',[sys.executable,PKG/'difftest/witness.py','--run-dir',rd/'counterexample','--isa-tools',isa,'--qemu72-dir',q72],seconds=900)
        cs=json.loads((rd/'counterexample/status.json').read_text());assert cs['counterexample_reproduced'] and cs['qemu_versions']==['72','11']
        gate('native_original_counterexample_and_lowering_regression')
        # Non-emptiness of the public preconditions is checked separately from VC compilation.
        run('precondition-witness',[sys.executable,PKG/'proof/witness.py','--run-dir',rd,'--qcp-home',qh],seconds=900,memory=34359738368)
        gate('precondition_nonempty')
        st.update(partial=False,passed=True,whole_kernel_verified=True,conclusion='original NaN-bit counterexample; NEON == RVV (R-000) for all inputs incl. NaN, no C-017b; only C-018',rc=0)
        return 0
    except Exception as e:
        st['error']=str(e);st['rc']=1
        (rd/'exception.log').write_text(traceback.format_exc())
        print(str(e),file=sys.stderr);return 1
    finally:save()
if __name__=='__main__':sys.exit(main())
