#!/usr/bin/env python3
"""Complete repaired argmaxpool proof and native fidelity gate (MSG-02q)."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

PKG=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(PKG/'difftest'))
from cases import suite,encode,stdout
sys.path.insert(0,str(PKG/'proof/lib'))
import copy_fidelity
import main_rvv
import main_neon

def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def tokens(b): return re.sub(rb'\s+',b'',b)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs',type=int,default=32)
    ap.add_argument('--run-dir',type=Path,required=True)
    a=ap.parse_args()
    if a.jobs!=32: ap.error('--jobs must be 32')
    run=a.run_dir.resolve();run.mkdir(parents=True,exist_ok=True)
    if any(run.iterdir()): ap.error('run-dir must be empty')
    s=dict(argv=[sys.executable,*sys.argv],cwd=os.getcwd(),jobs=32,partial=True,passed=False,
           proof_complete=False,checks_passed=False,records=[],gates=[],rc=1)
    env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(run/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(run/'zig-local'))
    begun=time.monotonic()
    def execute(tag,cmd,data=None,allowed=(0,),limit=32<<30,timeout=900):
        cmd=['prlimit','--as='+str(limit),'--core=0','--','timeout','-k','10',str(timeout),*map(str,cmd)]
        p=subprocess.run(cmd,cwd=run,env=env,input=data,capture_output=True,timeout=timeout+15)
        (run/(tag+'.stdout')).write_bytes(p.stdout);(run/(tag+'.stderr')).write_bytes(p.stderr)
        s['records'].append(dict(label=tag,argv=cmd,cwd=str(run),rc=p.returncode,
          stdin_sha256=hashlib.sha256(data or b'').hexdigest(),stdout_sha256=hashlib.sha256(p.stdout).hexdigest(),stderr_sha256=hashlib.sha256(p.stderr).hexdigest()))
        if p.returncode not in allowed: raise RuntimeError(tag+': rc='+str(p.returncode)+': '+p.stderr.decode(errors='replace')[-1600:])
        return p.stdout
    try:
        ledger=json.loads((PKG/'ledger.json').read_text());root=Path(ledger['repo_root'])
        env['RVV_PTR_LOWER_REPO']=str(root)
        ruletool=PKG/ledger['rule_tool_dir']
        tools=root/'research/sol-pipeline-comparison-20261030/tools'
        s['ledger_sha256']=sha(PKG/'ledger.json')
        for rel,h in ledger['pinned_files'].items():
            if sha(PKG/rel)!=h: raise RuntimeError('Package pin mismatch: '+rel)
        for path,h in ledger['external_files_sha256'].items():
            if sha(path)!=h: raise RuntimeError('External tool pin mismatch: '+path)
        for rel,h in ledger['tool_sha256'].items():
            if sha(tools/rel)!=h: raise RuntimeError('Compiler/QEMU pin mismatch: '+rel)
        lib=Path(ledger['shared_library'])
        if sha(lib/'SHA256SUMS')!=ledger['shared_library_manifest_sha256']: raise RuntimeError('Library manifest changed')
        for rel,h in ledger['shared_files_sha256'].items():
            if sha(lib/rel)!=h: raise RuntimeError('Shared library pin mismatch: '+rel)
        s['gates'].append(dict(name='source/tool/library pins',ok=True))
        for local in (PKG/'contracts').rglob('*.h'):
            reference=lib/local.relative_to(PKG/'contracts')
            b=local.read_bytes();expected=reference.read_bytes()
            if b!=expected: raise RuntimeError('Contract byte equality failed: '+str(local))
            mutant=(b.replace(b'Ensure',b'Require',1) if b'Ensure' in b
                    else b.replace(b'unsigned',b'signed',1) if b'unsigned' in b
                    else b.replace(b'Assertion',b'Prop',1))
            if tokens(mutant)==tokens(expected): raise RuntimeError('Contract mutation escaped')
        for rel in ['neon/strategies/neon_array.strategies', 'neon/strategies/neon_array_def.h', 'neon/strategies/neon_array_strategy_proof.v']:
            if (PKG/'contracts'/rel).read_bytes() != (lib/rel).read_bytes():
                raise RuntimeError('Strategy equality failed: '+rel)
        s['gates'].append(dict(name='contract equality plus predicate/type-token mutation rejection',ok=True))
        execute('named-intrinsics-differential',[sys.executable,PKG/'difftest/intrinsics.py','--jobs','32','--run-dir',run/'named-intrinsics'],timeout=1800)
        intrinsic_status=json.loads((run/'named-intrinsics/status.json').read_text())
        if not intrinsic_status['passed']or intrinsic_status['partial']:raise RuntimeError('Named model differential replay incomplete')
        s['gates'].append(dict(name='all 17 NEON and 8 RVV used named models, O0/O2 and three VLENs',ok=True,cases=sum(intrinsic_status['cases'].values())))
        a0=(PKG/'impl/f32-argmaxpool.A-neon.c').read_text()
        a0=a0.replace('int k = (int) pooling_elements;','size_t k = pooling_elements;')
        a0=a0.replace('for (; k > 0; k -= 9)', 'for (; k > 0; k = k > 9 ? k - 9 : 0)')
        if (PKG/'variants/f32-argmaxpool.A_fixed.c').read_text()!=a0:
            raise RuntimeError('A_fixed changed beyond size_t and saturating decrement')
        b0=(PKG/'impl/f32-argmaxpool.Bopt-rvv.c').read_text()
        for v,m in [('vi0','vm0'),('vi1','vm1'),('vi','vm')]:
            b0=b0.replace(f'__riscv_vfmax_vv_f32m8(vmax, {v}, vl)',f'__riscv_vmerge_vvm_f32m8(vmax, {v}, {m}, vl)')
        b0=b0.replace('int k = (int) pooling_elements - 1;', 'size_t k = pooling_elements - 1;')
        if (PKG/'variants/f32-argmaxpool.Bopt_fixed.c').read_text()!=b0: raise RuntimeError('Bopt_fixed changed beyond four selections and counter repair')
        for side,isa in [('A_fixed','neon'),('Bopt_fixed','rvv')]:
            execute('lower-'+side,[sys.executable,'-I',ruletool/'rvv_ptr_lower.py',
                    PKG/'variants'/('f32-argmaxpool.'+side+'.c'),'--isa',isa,'--out-dir',run/'lowered'/side])
        s['gates'].append(dict(name='pinned rule-tool repair lowering preflight',ok=True))
        # Required NEON X-C path, with the repaired function included verbatim.
        xc=run/'neon-xc';xc.mkdir()
        execute('preprocess-neon-xc',[ledger['preprocessor'],'-E','-P','-CC','-nostdinc',PKG/'proof/shim/neon/unit.c','-o',xc/'unit.i'])
        execute('lower-neon-xc',[sys.executable,'-I',ruletool/'rvv_ptr_lower.py',
            '--isa','neon','--preprocessed','--config',ruletool/'config-neon-xc.json',
            '--entry','test_neon','--out-dir',xc,xc/'unit.i'])
        operations=set(re.findall(r'\b((?:qcpo_|qcp_copy_)\w+)\s*\(', (xc/'qcp_neon_ptr_ops.proto.h').read_text()))
        shared=(PKG/'contracts/neon/neon_contracts.h').read_text()
        absent=sorted(name for name in operations if not re.search(r'\b'+name+r'\s*\(',shared))
        if absent: raise RuntimeError('NEON X-C operations missing from shared library: '+str(absent))
        s['gates'].append(dict(name='NEON X-C lowering and library operation coverage',ok=True,operations=len(operations)))
        execute('original-replay',[sys.executable,PKG/'difftest/run.py','--jobs','32','--run-dir',run/'original'],allowed=(3,))
        if not json.loads((run/'original/status.json').read_text())['phase_a_passed']: raise RuntimeError('Original cex replay incomplete')
        s['gates'].append(dict(name='original C/QEMU cex and ordinary-output replay',ok=True))
        execute('original-large-count-replay',[sys.executable,PKG/'difftest/large_count.py','--jobs','32','--run-dir',run/'original-large-count'],timeout=3700)
        if not json.loads((run/'original-large-count/status.json').read_text())['passed']: raise RuntimeError('Original large-count witness incomplete')
        s['gates'].append(dict(name='original K=2^31+1 C/QEMU witness with full initialized table',ok=True,scope='8 configurations; no repaired proof credit'))
        harness=(PKG/'difftest/harness.c').read_text()
        for old,new in [('A-neon','A_fixed'),('Bopt-rvv','Bopt_fixed')]:
            harness=harness.replace('"../impl/f32-argmaxpool.'+old+'.c"',json.dumps(str(PKG/'variants'/('f32-argmaxpool.'+new+'.c'))))
        (run/'harness.c').write_text(harness)
        # Execute the rule tool's actual native copy/wrapper bodies as well.
        native=run/'native-lowered';native.mkdir()
        body=(xc/'unit.normalized.c').read_text()
        body=body[body.index('void test_neon('):]
        (native/'neon.c').write_text('#include <arm_neon.h>\n#include <stdint.h>\n#include <stddef.h>\n#include <assert.h>\n#include '+json.dumps(str(xc/'qcp_neon_ptr_ops.h'))+'\n#define qcp_assert(c) assert(c)\n'+body)
        rvv=run/'lowered/Bopt_fixed'
        shutil.copy2(rvv/'qcp_rvv_ptr_ops.h',native/'qcp_rvv_ptr_ops.h')
        (native/'rvv.c').write_text((rvv/'f32-argmaxpool.Bopt_fixed.lowered.c').read_text())
        nh=harness
        for side,unit in [('A_fixed','neon'),('Bopt_fixed','rvv')]:
            nh=nh.replace(json.dumps(str(PKG/'variants'/('f32-argmaxpool.'+side+'.c'))),json.dumps(str(native/(unit+'.c'))))
        (run/'harness-native.c').write_text(nh)
        s['copy_fidelity']=copy_fidelity.check(nh,(native/'neon.c').read_text(),body,native/'neon.c',xc/'qcp_neon_ptr_ops.h',(xc/'qcp_neon_ptr_ops.h').read_text())
        cpp=execute('cpp-native-copy-fidelity',[tools/'ziglang/zig','cc','-target','aarch64-linux-musl',
            '-DTEST_NEON','-DQCP_XC_ALIASCHECK','-E','-dD',run/'harness-native.c'],limit=16<<30,timeout=180).decode()
        copy_fidelity.cpp_check(cpp,(xc/'qcp_neon_ptr_ops.h').read_text())
        s['copy_fidelity'].update(native_header_sha256=sha(xc/'qcp_neon_ptr_ops.h'),preprocessed_sha256=sha(run/'cpp-native-copy-fidelity.stdout'))
        s['copy_fidelity']['rvv_copy_calls']=copy_fidelity.rvv_source_check(nh,(native/'rvv.c').read_text(),(rvv/'f32-argmaxpool.Bopt_fixed.lowered.c').read_text(),native/'rvv.c',native/'qcp_rvv_ptr_ops.h',(rvv/'qcp_rvv_ptr_ops.h').read_text())
        cpp=execute('cpp-native-rvv-copy-fidelity',[tools/'ziglang/zig','cc','-target','riscv64-linux-musl',
            '-mcpu=baseline_rv64+v','-E','-dD',run/'harness-native.c'],limit=16<<30,timeout=180).decode()
        copy_fidelity.rvv_cpp_check(cpp,(rvv/'qcp_rvv_ptr_ops.h').read_text())
        s['copy_fidelity']['rvv_native_header_sha256']=sha(rvv/'qcp_rvv_ptr_ops.h')
        if sha(native/'qcp_rvv_ptr_ops.h')!=sha(rvv/'qcp_rvv_ptr_ops.h'): raise RuntimeError('RVV native header copy changed')
        s['gates'].append(dict(name='MSG-02q generated copy native include/call/no-redefinition + mutation controls',ok=True))
        def build(t):
            side,opt,mode=t;exe=run/(side+'-'+opt+'-'+mode+'.elf')
            target=['-target','aarch64-linux-musl','-DTEST_NEON'] if side=='A_fixed' else ['-target','riscv64-linux-musl','-mcpu=baseline_rv64+v']
            if side=='A_fixed' and mode=='lowered': target+=['-DQCP_XC_ALIASCHECK']
            h=run/('harness-native.c' if mode=='lowered' else 'harness.c')
            execute('build-'+side+'-'+opt+'-'+mode,[tools/'ziglang/zig','cc',*target,'-'+opt,*ledger['compiler_flags'],h,'-o',exe],limit=16<<30)
            return t,exe
        with ThreadPoolExecutor(max_workers=32) as pool:
            binaries=dict(pool.map(build,[(side,opt,mode) for side in ('A_fixed','Bopt_fixed') for opt in ('O0','O2') for mode in ('variant','lowered')]))
        cases=suite();data=encode(cases);expected=stdout(cases,'A')
        (run/'suite.in').write_bytes(data);(run/'expected-repaired.stdout').write_bytes(expected)
        def test(t):
            side,opt,v,mode=t
            cmd=[tools/'qemu-aarch64-static'] if side=='A_fixed' else [tools/'qemu-riscv64-static','-cpu',f'rv64,v=true,vlen={v},elen=64,vext_spec=v1.0']
            actual=execute(side+'-'+opt+'-v'+str(v)+'-'+mode,[*cmd,binaries[side,opt,mode]],data,limit=8<<30,timeout=180)
            if actual!=expected: raise RuntimeError('Repaired output mismatch: '+str(t))
            return dict(side=side,opt=opt,vlen=v,source=mode,cases=len(cases),lanes=sum(c['p']*c['c'] for c in cases),matches_expected=True)
        with ThreadPoolExecutor(max_workers=32) as pool:
            s['repaired_configs']=list(pool.map(test,[(side,opt,v,mode) for side in ('A_fixed','Bopt_fixed') for opt in ('O0','O2') for v in ([0] if side=='A_fixed' else [128,256,512]) for mode in ('variant','lowered')]))
        s['binary_sha256']={side+'-'+opt+'-'+mode:sha(exe) for (side,opt,mode),exe in binaries.items()}
        s['gates'].append(dict(name='repaired pair and native lowered actual-copy replay',ok=True,scope='293 small-pool cases; no large-pool equivalence credit'))
        coqdir=run/'coq';coqdir.mkdir()
        flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags'][2:]
        allow={line.split('#')[0].strip() for line in (PKG/'proof/assumptions-allowlist.txt').read_text().splitlines() if line.split('#')[0].strip()}
        s['coq_assumptions']={}
        def check_assumptions(label, output, source):
            seen=set(re.findall(r'^([A-Za-z_][\w.\x27]*)\s*:',output,re.M)) - {'Axioms'}
            if seen-allow: raise RuntimeError('Unexpected Coq assumptions: '+str(seen-allow))
            if 'addr_of_arrow_field_inv' in output: raise RuntimeError('Forbidden axiom')
            n=source.read_text().count('Print Assumptions ')
            if output.count('Closed under the global context')+output.count('Axioms:')!=n: raise RuntimeError('Missing assumption reports')
            s['coq_assumptions'][label]=sorted(seen)
        def compile_coq(name, assumptions):
            output=execute('coq-'+name,[root/'.local/qcp/env-exec.sh','coqc',*flags,'-Q',coqdir,'CountProof',coqdir/name],timeout=120).decode()
            if assumptions: check_assumptions(name,output,coqdir/name)
        for name in ['Model.v','CountWitness.v','CountRepair.v','MemoryInitGap.v','MemorySnapshotGap.v']:
            shutil.copy2(PKG/'spec'/name,coqdir/name)
            compile_coq(name, True)
        s['gates'].append(dict(name='L1 large-count arithmetic/control/scan witnesses',ok=True,scope='no C-to-model bridge theorem'))
        execute('qcp-unsigned-counters',[root/'.local/qcp/env-exec.sh','qcp','--arch=64','--endian=little',
            '--no-float-finite-vc','--no-exec-info','--input-file='+str(PKG/'proof/qcp-regression/unsigned_counters.c'),
            '--coq-output-dir='+str(coqdir),'--coq-logic-path=CountProof'],timeout=120)
        goal=(coqdir/'unsigned_counters_goal.v').read_text()
        fields=re.findall(r'^Axiom (proof_of_\w+)\s*:',goal,re.M)
        if len(fields)!=9: raise RuntimeError('Unexpected unsigned counter obligation inventory')
        scan=execute('b1-unsigned-counters',[sys.executable,PKG/'proof/lib/scan_goal.py',coqdir/'unsigned_counters_goal.v']).decode()
        if '0 VCs with duplicate-address LHS' not in scan: raise RuntimeError('B1 scan rejected unsigned counter unit')
        compile_coq('unsigned_counters_goal.v',False)
        for name in ['CountChecked.v','CountFinal.v']:
            shutil.copy2(PKG/'proof/bridge'/name,coqdir/name)
            compile_coq(name,name=='CountFinal.v')
        s['gates'].append(dict(name='actual C unsigned counter unit VC_Correct + B1 + assumptions',ok=True,fields=len(fields),scope='counter operations only, not whole kernel'))
        # Regenerate and compile the library strategy soundness proof in this empty run.
        strat=run/'neon-array-strategy';strat.mkdir()
        for source in (PKG/'contracts/neon/strategies').iterdir(): shutil.copy2(source,strat/source.name)
        execute('neon-array-strategy-generate',[root/'.local/qcp/QCP-V2.1.4/linux-binary/StrategyCheck',
            '--arch=64','--endian=little','--no-exec-info','--input-file='+str(strat/'neon_array.strategies'),
            '--coq-output-dir='+str(strat),'--coq-logic-path=neon_array'],timeout=120)
        neon=run/'neon-lib';neon.mkdir()
        for name in ['NeonLib.v','NeonLibFacts.v','NeonLibLengths.v']:
            shutil.copy2(lib/'neon'/name,neon/name)
            execute('coq-'+name,[root/'.local/qcp/env-exec.sh','coqc',*flags,'-Q',neon,'NeonLib',neon/name],timeout=300)
        for name in ['neon_array_strategy_goal.v','neon_array_strategy_proof.v']:
            execute('coq-'+name,[root/'.local/qcp/env-exec.sh','coqc',*flags,'-Q',neon,'NeonLib','-Q',strat,'neon_array',strat/name],timeout=120)
        s['gates'].append(dict(name='v1.5 shared NEON library and ten strategy proofs',ok=True))
        apcoq=run/'argmaxpool';apcoq.mkdir()
        tailflags=[*flags,'-Q',neon,'NeonLib','-Q',strat,'neon_array','-Q',apcoq,'ArgmaxPool']
        for name in ['NeonStructs.v','MixedWindows.v','MixedWindowsFinal.v','TailLane.v','MemoryWindows.v','MemoryWindowsFinal.v']:
            shutil.copy2(PKG/'spec'/name,apcoq/name)
            output=execute('coq-'+name,[root/'.local/qcp/env-exec.sh','coqc',*tailflags,apcoq/name],timeout=120).decode()
            if name in ['TailLane.v','MixedWindowsFinal.v','MemoryWindowsFinal.v']: check_assumptions(name,output,apcoq/name)
        s['gates'].append(dict(name='shared-library arbitrary inactive-lane noninterference bridge',ok=True))
        rvvlib=run/'rvv-lib';rvvlib.mkdir()
        orderflags=[*tailflags,'-Q',rvvlib,'VektoRvv']
        for name in ['RvvModel.v','RvvNan.v']:
            shutil.copy2(lib/'rvv'/name,rvvlib/name)
            execute('coq-rvv-'+name,[root/'.local/qcp/env-exec.sh','coqc',*orderflags,rvvlib/name],timeout=300)
        for name in ['FloatOrder.v','EncodingOrder.v','BitPool.v','VectorLanes.v','ByteWindow.v','OrderFinal.v']:
            shutil.copy2(PKG/'spec'/name,apcoq/name)
            output=execute('coq-order-'+name,[root/'.local/qcp/env-exec.sh','coqc',*orderflags,apcoq/name],timeout=180).decode()
            if name=='OrderFinal.v': check_assumptions(name,output,apcoq/name)
        s['gates'].append(dict(name='shared-library all-bits compare/select and tiled-versus-unrolled scan bridge',ok=True,scope='pure model; no full C-to-model credit'))
        ptrstrat=run/'ptr-array-strategy';ptrstrat.mkdir()
        for source in (PKG/'proof/strategies/ptr_array').iterdir(): shutil.copy2(source,ptrstrat/source.name)
        execute('ptr-array-strategy-generate',[root/'.local/qcp/QCP-V2.1.4/linux-binary/StrategyCheck',
            '--arch=64','--endian=little','--no-exec-info','--input-file='+str(ptrstrat/'ptr_array.strategies'),
            '--coq-output-dir='+str(ptrstrat),'--coq-logic-path=PtrStrategy'],timeout=120)
        ptrflags=[*flags,'-Q',ptrstrat,'PtrStrategy']
        for name in ['ptr_array_strategy_goal.v','ptr_array_strategy_proof.v']:
            execute('coq-ptr-'+name,[root/'.local/qcp/env-exec.sh','coqc',*ptrflags,ptrstrat/name],timeout=120)
        ptrout=run/'ptr-read';ptrout.mkdir()
        execute('qcp-ptr-read',[root/'.local/qcp/env-exec.sh','qcp','--arch=64','--endian=little',
            '--no-float-finite-vc','--no-exec-info','--input-file='+str(PKG/'proof/qcp-regression/read_pointer.c'),
            '--coq-output-dir='+str(ptrout),'--coq-logic-path=PtrProof','-slp',str(ptrstrat),'PtrStrategy'],timeout=120)
        for name in ['read_pointer_goal.v','PtrChecked.v','PtrFinal.v']:
            if name.startswith('Ptr'): shutil.copy2(PKG/'proof/bridge'/name,ptrout/name)
            output=execute('coq-ptr-'+name,[root/'.local/qcp/env-exec.sh','coqc',*ptrflags,'-Q',ptrout,'PtrProof',ptrout/name],timeout=120).decode()
            if name=='PtrFinal.v': check_assumptions(name,output,ptrout/name)
        s['gates'].append(dict(name='ordinary pointer-table read VC_Correct and six memory strategy proofs',ok=True))
        s['full_rvv_main']=main_rvv.replay(PKG,run,root,flags,apcoq,neon,rvvlib,ptrstrat,strat,
            run/'lowered/Bopt_fixed/f32-argmaxpool.Bopt_fixed.lowered.c',execute,check_assumptions)
        s['gates'].append(dict(name='complete Bopt_fixed C VC_Correct at VLEN128/256/512',ok=True,fields=492,scope='RVV only; complete pair also requires NEON'))
        s['full_neon_main']=main_neon.replay(PKG,run,root,flags,apcoq,neon,rvvlib,ptrstrat,strat,
            xc/'unit.normalized.c',execute,check_assumptions)
        s['gates'].append(dict(name='complete A_fixed C VC_Correct',ok=True,fields=375))
        contracts=[]
        for unit in [PKG/'spec.c',run/'main-neon/neon.c',*[run/('main-rvv'+str(v))/('rvv'+str(v)+'.c')for v in (128,256,512)]]:
            text=unit.read_text();body=text[text.index('void argmaxpool_spec(')if unit.name=='spec.c'else text.index('void test_'):]
            match=re.search(r'/\*@ With .*?\bEnsure (.*?)\*/',body,re.S)
            if not match:raise RuntimeError('Missing whole-function contract: '+str(unit))
            contracts.append(tokens(match[1].encode()))
        if any(c!=contracts[0]for c in contracts[1:]):raise RuntimeError('Whole-body common observation/frame postcondition mismatch')
        s['gates'].append(dict(name='same exact common bitwise value/index and option-cell frame postcondition',ok=True))
        s['previous_tail_probe']={} 
        for name in ['float_full','float_mixed','uint_full','uint_mixed']:
            tag='qcp-tail-'+name
            source=PKG/'proof/qcp-regression/previous-tail'/(name+'.c')
            execute('cpp-tail-'+name,[ledger['preprocessor'],'-E','-P','-CC','-nostdinc',source,'-o',run/(name+'.i')])
            execute(tag,[root/'.local/qcp/env-exec.sh','qcp','--arch=64','--endian=little',
                '--no-float-finite-vc','--no-exec-info','--input-file='+str(run/(name+'.i')),
                '--coq-output-dir='+str(run/(name+'-out')),'--coq-logic-path=PreviousTail','-slp',str(strat),'neon_array'],allowed=(0,1),timeout=60)
            rec=next(x for x in s['records'] if x['label']==tag)
            log=(run/(tag+'.stdout')).read_text()+(run/(tag+'.stderr')).read_text()
            s['previous_tail_probe'][name]=dict(rc=rec['rc'],requires_initialized_array=('Cannot derive the precondition of function qcpo_vld1q_' in log))
            if (rec['rc']!=0 or 'Successfully finished symbolic execution' not in log):
                raise RuntimeError('v1.5 previous-tail load failed: '+name)
            out=run/(name+'-out')
            scan=execute('b1-tail-'+name,[sys.executable,PKG/'proof/lib/scan_goal.py',out/(name+'_goal.v')]).decode()
            if '0 VCs with duplicate-address LHS' not in scan: raise RuntimeError('B1 rejected tail unit '+name)
            for source in [name+'_goal.v','TailChecked.v','TailFinal.v']:
                if source in ['TailChecked.v','TailFinal.v']: shutil.copy2(PKG/'proof/bridge/previous-tail'/name/source,out/source)
                output=execute('coq-tail-'+name+'-'+source,[root/'.local/qcp/env-exec.sh','coqc',*tailflags,'-Q',out,'PreviousTail',out/source],timeout=120).decode()
                if source=='TailFinal.v': check_assumptions(name+'-'+source,output,out/source)
        bad=[name for name,result in s['previous_tail_probe'].items() if result['rc']!=0]
        if bad:
            s['blocked']=[*([ledger['blocker']] if ledger['blocker'] else []),*ledger['missing_full_proof']]
            s['gates'].append(dict(name='A previous-output partial-initialization contract coverage',ok=False,fixtures=bad))
            if not all(s['previous_tail_probe'][name]['requires_initialized_array'] for name in bad):
                raise RuntimeError('Unexpected QCP failure; inspect previous-tail logs: '+', '.join(bad))
            raise RuntimeError('Existing four-lane load contracts do not cover initialized prefix plus undef tail: '+', '.join(bad))
        s['gates'].append(dict(name='A previous-output partial-initialization contract coverage',ok=True))
        s['input_holes_probe']={}
        for name in ['float_holes','float_pair']:
            source=PKG/'proof/qcp-regression/input-holes'/(name+'.c')
            execute('cpp-holes-'+name,[ledger['preprocessor'],'-E','-P','-CC','-nostdinc',source,'-o',run/(name+'.i')])
            execute('qcp-holes-'+name,[root/'.local/qcp/env-exec.sh','qcp','--arch=64','--endian=little',
                '--no-float-finite-vc','--no-exec-info','--input-file='+str(run/(name+'.i')),
                '--coq-output-dir='+str(run/(name+'-out')),'--coq-logic-path=InputHoles','-slp',str(strat),'neon_array'],timeout=60)
            out=run/(name+'-out')
            fields=re.findall(r'^Axiom (proof_of_\w+)\s*:',(out/(name+'_goal.v')).read_text(),re.M)
            s['input_holes_probe'][name]=dict(rc=0,fields=len(fields),scope='all generated call and resource bridge fields')
            scan=execute('b1-holes-'+name,[sys.executable,PKG/'proof/lib/scan_goal.py',out/(name+'_goal.v')]).decode()
            if '0 VCs with duplicate-address LHS' not in scan: raise RuntimeError('B1 rejected mixed window '+name)
            for source in [name+'_goal.v','TailChecked.v','TailFinal.v']:
                if source in ['TailChecked.v','TailFinal.v']: shutil.copy2(PKG/'proof/bridge/input-holes'/name/source,out/source)
                output=execute('coq-holes-'+name+'-'+source,[root/'.local/qcp/env-exec.sh','coqc',*tailflags,'-Q',out,'InputHoles',out/source],timeout=120).decode()
                if source=='TailFinal.v': check_assumptions(name+'-'+source,output,out/source)
        s['gates'].append(dict(name='interleaved initialized input snapshots preserved through actual loads',ok=True))
        scan=execute('b1-all-goals',[sys.executable,PKG/'proof/lib/scan_goal.py',*sorted(run.rglob('*_goal.v'))]).decode()
        if '0 VCs with duplicate-address LHS' not in scan: raise RuntimeError('B1 rejected generated goal inventory')
        for rel,h in ledger['pinned_files'].items():
            if sha(PKG/rel)!=h: raise RuntimeError('Package changed during check: '+rel)
        s['gates'].append(dict(name='copy contracts with actual-body differential fidelity (MSG-02q)',ok=True,scope='fidelity from differential tests, not implementation proof'))
        s['remaining']=[]
        s.update(checks_passed=True,partial=False,passed=True,proof_complete=True,rc=0)
    except Exception as e:
        s['error']=repr(e)
    finally:
        s['seconds']=round(time.monotonic()-begun,3)
        s['records'].sort(key=lambda x:x['label'])
        (run/'status.json').write_text(json.dumps(s,indent=2,ensure_ascii=False)+'\n')
        print(json.dumps({k:s.get(k) for k in ('checks_passed','partial','passed','proof_complete','rc','seconds','error')},ensure_ascii=False))
    return s['rc']
if __name__=='__main__': sys.exit(main())
