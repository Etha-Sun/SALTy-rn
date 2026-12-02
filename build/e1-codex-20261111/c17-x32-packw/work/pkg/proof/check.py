#!/usr/bin/env python3
"""Replay pinned evidence; rc=3 means partial, never whole-kernel success."""
import argparse
import datetime
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
import struct

PKG=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(PKG/'difftest'))
import run as dt
import run_native
import coq_models
import gen_rvv
import rvv_qcp
import audit_library
import audit_contracts
import call_inventory

def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=32)
    parser.add_argument('--run-dir',type=Path,required=True)
    parser.add_argument('--evidence-only',action='store_true',help='skip native QCP full-kernel generation; still partial')
    parser.add_argument('--native-only',action='store_true',help='replay approved native repair only; returns partial rc=3')
    parser.add_argument('--neon-only',action='store_true',help='fresh original-A source VCs only; still partial rc=3')
    parser.add_argument('--comparator-only',action='store_true',help='fresh comparator source VCs only; still partial rc=3')
    args=parser.parse_args()
    if sum([args.native_only,args.neon_only,args.comparator_only,args.evidence_only])>1:parser.error('choose only one component mode')
    if args.jobs!=32:parser.error('--jobs 32 required')
    rd=args.run_dir.resolve()
    if rd.exists() and any(rd.iterdir()):parser.error('run directory must be empty')
    rd.mkdir(parents=True,exist_ok=True)
    start=time.monotonic()
    status=dict(argv=[sys.executable,*sys.argv],cwd=os.getcwd(),jobs=32,partial=True,passed=False,rc=1,
                started_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),gates=[],commands=[],check_py_sha256=sha(__file__))
    def gate(name,detail):
        status['gates'].append(dict(name=name,passed=True,detail=detail));print('PASS',name,flush=True)
        (rd/'status.json').write_text(json.dumps(status,indent=2)+'\n')
    def execute(cmd,name,timeout=600):
        result=dt.execute(cmd,rd,name,timeout=timeout);status['commands'].append(result);return result
    try:
        ledger=json.loads((PKG/'ledger.json').read_text());status['ledger_sha256']=sha(PKG/'ledger.json')
        root=Path(ledger['repository']);lib=Path(ledger['library'])
        for name,expected in ledger['pins'].items():
            p=Path(name) if name.startswith('/') else PKG/name
            if sha(p)!=expected:raise RuntimeError('pin differs: '+str(p))
        for name,expected in ledger['source_git_blobs'].items():
            data=(PKG/'impl'/name).read_bytes()
            assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==expected,name
        gate('pins-and-source-identity','unified library 1.6.6; rule tool 1.21.0; frozen original source blobs')
        patch_dir=rd/'patch';patch_dir.mkdir()
        source=PKG/'impl/x32-packw-gemm-goi.Bopt-rvv.c'
        shutil.copy2(source,patch_dir/source.name)
        execute(['patch','--fuzz=0','--batch','--forward','--directory='+str(patch_dir),'-p1','-i',PKG/'variants/Bopt_fixed-padding.patch'],'patch-fixed')
        assert (patch_dir/source.name).read_bytes()==(PKG/'variants/x32-packw-gemm-goi.Bopt_fixed-rvv.c').read_bytes()
        assert 'offset' not in (rd/'patch-fixed.stdout').read_text().lower()
        gate('semantic-patch-replay','fuzz=0; no offsets; exact variant bytes')
        if args.neon_only or args.comparator_only:
            component='neon'if args.neon_only else'comparator'
            spec=importlib.util.spec_from_file_location('c17_'+component,PKG/'proof'/component/'replay.py')
            module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
            result=module.run(rd/('source-'+component),jobs=32)
            key='neon_source_VC_Correct'if component=='neon'else'comparator_VC_Correct'
            if not result.get(key):raise RuntimeError(component+' source component failed: '+str(result.get('error')))
            gate('fresh-source-'+component,result)
            status.update(verdict='PARTIAL_SOURCE_COMPONENT_ONLY',rc=3,blocked=ledger['unresolved'])
            return 3
        if args.native_only:
            native=run_native.run(rd/'qemu-native',jobs=32)
            gate('approved-repair-native-full-state',dict(configs=len(native['configs']),cases_per_config=native['cases_per_config'],assembly=native['assembly']))
            status.update(verdict='PARTIAL_NATIVE_REPAIR_ONLY',rc=3,blocked=ledger['unresolved'])
            return 3
        tool=Path(ledger['rule_tool'])
        sides=[('rvv',source,[]),('fixed',PKG/'variants/x32-packw-gemm-goi.Bopt_fixed-rvv.c',[]),
               ('neon',PKG/'impl/x32-packw-gemm-goi.A-neon.c',['--isa','neon','--config',root/'tools/rvv_ptr_lower/config-neon-xc.json'])]
        for side,src,extra in sides:
            out=rd/('lowered-'+side)
            execute([sys.executable,tool,src,*extra,'--out-dir',out],'lower-'+side)
            for p in (PKG/('proof/lowered-'+side)).iterdir():
                assert p.is_file() and p.read_bytes()==(out/p.name).read_bytes(),str(p)
        gate('lowering-replay','A, Bopt, Bopt_fixed; all generated artifacts identical')
        audit=audit_library.run(rd/'intrinsic-audit.json')
        assert audit==json.loads((PKG/'evidence/intrinsic-audit-v166.json').read_text())
        gate('library-name-coverage',str(len(audit['records']))+' call names across three generated units; not source call closure')
        driver=(PKG/'difftest/driver.c').read_text()
        for side in ('rvv','fixed'):
            name='Bopt' if side=='rvv' else 'Bopt_fixed'
            rel=f'../proof/lowered-{side}/x32-packw-gemm-goi.{name}-rvv.lowered.c'
            assert '#include "'+rel+'"' in driver
            assert 'qcp_p_copy_vuint32m2x2_t(' in (PKG/('proof/lowered-'+side)/Path(rel).name).read_text()
            assert '*qcp_r = *qcp_a;' in (PKG/('proof/lowered-'+side)/'qcp_rvv_ptr_ops.h').read_text()
        assert '#include "../proof/lowered-neon/qcp_neon_ptr_ops.h"' in driver
        assert '#include "../proof/lowered-neon/x32-packw-gemm-goi.A-neon.normalized.c"' in driver
        for name in ('qcp_p_copy_vuint32m2x2_t','qcpo_tuple_get_uint32x2x2_t','qcpo_tuple_set_uint32x2x2_t'):
            assert name not in driver
        assert '-ffp-contract=off' in (PKG/'difftest/run.py').read_text()
        assert '-DQCP_XC_ALIASCHECK=1' in (PKG/'difftest/run.py').read_text()
        gate('generated-helper-bodies','native generated include chains; original copy/get/set bodies; no driver redefinitions')
        native=run_native.run(rd/'qemu-native',jobs=32)
        gate('native-original-fixed-full-state',dict(configs=len(native['configs']),cases_per_config=native['cases_per_config'],assembly=native['assembly']))
        minimal={}
        for name in ['neon-72','rvv-128-72','fixed-128-72']:
            data=(rd/'qemu-native'/(name+'.bin')).read_bytes()
            minimal[name]=list(struct.unpack('<4I',data[48:64]))
        assert minimal['neon-72']==[0,0,0x40000000,0xdeadbeef]
        assert minimal['rvv-128-72']==[0,0xdeadbeef,0x40000000,0]
        assert minimal['fixed-128-72']==minimal['neon-72']
        gate('original-counterexample-C-QEMU',dict(g=1,nc=1,kc=1,bias='NULL',fill='0xdeadbeef',extra_bytes=0,first_four_words=minimal))
        result=dt.run(rd/'qemu',jobs=32)
        assert len(result['configs'])==40
        gate('qemu-full-state',dict(configs=40,cases_per_config=result['cases_per_config'],different=result['source_differing_cases'],equal=result['source_equal_cases']))
        if args.evidence_only:
            status.update(verdict='PARTIAL_EVIDENCE_ONLY',rc=3,blocked=['source proof replay omitted'])
            return 3
        components={}
        for component in ('neon','comparator','rvv'):
            spec=importlib.util.spec_from_file_location('c17_'+component,PKG/'proof'/component/'replay.py')
            module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
            result=module.run(rd/('source-'+component),jobs=32)
            key={'neon':'neon_source_VC_Correct','comparator':'comparator_VC_Correct','rvv':'rvv_source_VC_Correct'}[component]
            assert result.get(key),(component,result.get('error'))
            components[component]=result
            gate('fresh-source-'+component,{k:v for k,v in result.items()if k!='commands'})
        contracts=audit_contracts.run(PKG/'proof/neon/kernel.c',rd/'source-rvv/qcp-full',PKG/'proof/comparator',rd/'contract-audit.json')
        assert not contracts['partial'] and not contracts['missing']
        gate('all-actual-contracts-and-mutations',contracts)
        closure=call_inventory.run(PKG/'proof/neon/kernel.c',rd/'source-rvv/qcp-full',PKG/'proof/comparator',rd/'call-closure.json',proof_root=rd)
        assert closure['full_call_closure']
        gate('actual-source-call-closure',closure)
        for name,expected in ledger['pins'].items():
            assert sha(Path(name)if name.startswith('/')else PKG/name)==expected,('pin changed during replay',name)
        status.update(verdict='ORIGINAL_INEQUIVALENT_APPROVED_FIXED_EQUIVALENT',rc=0,partial=False,passed=True,
                      whole_kernel_proved=True,verification_scope=ledger['verification_scope'],
                      fixed_profiles=[128,256,512],original_equivalent=False,
                      source_VC_fields=dict(A=228,B_fixed=795,comparator=36),blocked=[])
    except Exception as exc:
        status['verdict']='ERROR';status['error']=repr(exc);print('ERROR',repr(exc),flush=True)
    finally:
        status['seconds']=round(time.monotonic()-start,3)
        status['finished_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat()
        (rd/'status.json').write_text(json.dumps(status,indent=2)+'\n')
        print('rc=%d partial=%s passed=%s'%(status['rc'],str(status['partial']).lower(),str(status['passed']).lower()),flush=True)
    return status['rc']
if __name__=='__main__':sys.exit(main())
