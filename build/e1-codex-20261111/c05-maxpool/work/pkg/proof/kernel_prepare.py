"""Prepare complete actual kernel units with the public strong contracts.
QCP frontend mode also symbolically executes; it grants no proof credit.
"""
from pathlib import Path
import argparse,hashlib,json,re,subprocess,time,shutil
from kernel_lower import run as lower
from source_tokens import tokens
from bridge.kernel_contract import PRELUDE,CONTRACT,ARGS,rvv_contract
from kernel_units import initial_parameters
from bridge.kernel_types import rvv as rvv_types, neon as neon_types

def extract(text,name):
    pos=text.index('void '+name+'(');brace=text.index('{',pos);end=brace+1;depth=1
    while depth:depth+=(text[end]=='{')-(text[end]=='}');end+=1
    return text[pos:brace],text[brace:end]

def run(pkg,rd,ledger,parse_only=True,isa_filter='both'):
    pkg,rd=Path(pkg),Path(rd);assert not rd.exists()or not any(rd.iterdir());rd.mkdir(parents=True,exist_ok=True)
    p=ledger['pinned_tools'];lib=Path(ledger['library']['path'])
    s=dict(scope='complete_actual_kernel_contract_surface_preparation',partial=True,
        whole_kernel_verified=False,parse_only=parse_only,commands=[],units=[])
    def execute(label,cmd):
        cmd=list(map(str,cmd));t=time.monotonic()
        with (rd/(label+'.stdout')).open('w')as out,(rd/(label+'.stderr')).open('w')as err:
            try:q=subprocess.run(cmd,cwd=rd,stdout=out,stderr=err,timeout=120);rc=q.returncode
            except subprocess.TimeoutExpired:rc=124
        s['commands'].append(dict(label=label,argv=cmd,cwd=str(rd),returncode=rc,
            timeout_seconds=120,seconds=time.monotonic()-t))
        assert rc==0,label+': '+(rd/(label+'.stderr')).read_text()[-1800:]
    try:
        for item in p.values():assert hashlib.sha256(Path(item['path']).read_bytes()).hexdigest()==item['sha256']
        for n,h in ledger['library']['files'].items():assert hashlib.sha256((lib/n).read_bytes()).hexdigest()==h
        low=rd/'lowered';lower(pkg,low,ledger)
        st=rd/'strategies';st.mkdir();so=rd/'strategy_coq';so.mkdir()
        shutil.copyfile(pkg/'proof/strategies/c05_kernel.strategies',st/'c05_kernel.strategies')
        execute('strategy-generate',[p['StrategyCheck']['path'],'--arch=64','--endian=little',
            '--no-exec-info','--input-file='+str(st/'c05_kernel.strategies'),
            '--coq-output-dir='+str(so),'--coq-logic-path=c05_kernel'])
        shutil.copyfile(pkg/'proof/strategies/c05_kernel_strategy_proof.v',so/'c05_kernel_strategy_proof.v')
        flags=json.loads(Path(p['coq_flags']['path']).read_text())['flags']+['-R',str(so),'c05_kernel']
        for name in ['c05_kernel_strategy_goal','c05_kernel_strategy_proof']:
            execute(name,[p['env_exec']['path'],p['prlimit']['path'],'--as=34359738368','--',*flags,so/(name+'.v')])
        log=(rd/'c05_kernel_strategy_proof.stdout').read_text()
        allow=[x.split('#')[0].strip()for x in (pkg/'proof/assumptions-allowlist.txt').read_text().splitlines()]
        axioms=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',log,re.M))-{'Axioms'}
        assert 'addr_of_arrow_field_inv' not in log
        assert not [n for n in axioms if not any(a and(n==a or a.endswith('.'+n))for a in allow)]
        s.update(strategy_proof_compiled=True,strategy_assumptions=sorted(axioms))

        for isa,name,source in [('neon','test_neon',low/'neon/neon.i.normalized.c'),
                                ('rvv','test_rvv',low/'rvv/f32-maxpool.Bopt-rvv.lowered.c')]:
            if isa_filter not in ['both',isa]:continue
            for vlen in ([128]if isa=='neon'else[128,256,512]):
                ns=isa+str(vlen);d=rd/ns;d.mkdir();sig,raw_body=extract(source.read_text(),name)
                body,cuts=initial_parameters(isa,raw_body,vlen)
                normalize=lambda t:re.sub(r'\s+','',t.replace('restrict','').replace('XNN_OOB_READS',''))
                assert normalize(sig)==normalize('void '+name+'('+ARGS+')')
                hdr=lib/('neon/neon_contracts.h'if isa=='neon'else'rvv/rvv_contracts_vlen'+str(vlen)+'.h')
                prefix=hdr.read_text()+'\n/*@ include strategies \"c05_kernel.strategies\" */\n'+PRELUDE.replace('typedef unsigned long long size_t;\n','')
                prefix+='''\n/*@ Import Coq Require Import MaxPool.ReadCell MaxPool.NeonInput MaxPool.KernelBorrow MaxPool.RvvKernel */
/*@ Extern Coq (mp_data:MPFloatMap->Assertion) (mp_uninit:list Z->Assertion)
 (mp_extra_groups:Z->Z) (mp_k_after:Z->Z->Z)
 (mp_pass_complete:MPFloatMap->MPPtrMap->MPOutput->Z->Z->Z->Z->Z->Z->fp32->fp32->MPOutput)
 (mp_u64:Z->Z) (mp_pointer_count:Z->Z)
 (mp_rvv_row_cursor:MPPtrMap->Z->Z->Z->Z->Z)
 (mp_read_values:MPFloatMap->Z->Z->list fp32) (mp_read_rest:MPFloatMap->Z->Z->Assertion)
 (mp_rvv_clamp_rel:MPFloatMap->MPPtrMap->Z->Z->Z->Z->Z->fp32->fp32->list Z->Prop)
 (mp_rvv_numeric_floats:MPFloatMap->MPPtrMap->Z->Z->Z->Z->Z->fp32->fp32->list fp32)
 (mp_rvv_acc_rel:MPFloatMap->MPPtrMap->Z->Z->Z->Z->Z->list Z->Prop)
 (mp_final_partial:MPFloatMap->MPPtrMap->MPOutput->Z->Z->Z->Z->Z->fp32->fp32->MPOutput)
 (mp_output_cells4:MPOutput->Z->list (option fp32))
 (mp_write_rest:list Z->MPOutput->Z->Z->Assertion)
 (mp_neon_active:MPFloatMap->MPPtrMap->Z->Z->Z->Z->Z->Z->fp32->fp32->list Z->Prop)
 (mp_neon_pass_vector:MPFloatMap->MPPtrMap->Z->Z->Z->Z->Z->fp32->fp32->list Z)
 (mp_input_rest4:MPFloatMap->list Z->Z->Assertion)
 (mp_input_cells4:MPFloatMap->Z->list (option fp32)) (mp_values4:MPFloatMap->Z->list fp32)
 (mp_ptr_data:MPPtrMap->Assertion) (mp_fpop:MPFloatMap->Z->MPFloatMap)
 (mp_ptr_get:MPPtrMap->Z->Z) (mp_ptr_pop:MPPtrMap->Z->MPPtrMap)
 (mp_table_at:Z->Z->Z->Z) (mp_offset_at:Z->Z->Z->Z) (mp_output_at:Z->Z->Z->Z)
 (mp_table_read_cursor:Z->Z->Z->Z->Z) (mp_table_cursor:Z->Z->Z->Z)
 (mp_row_pointer:MPPtrMap->Z->Z->Z->Z->Z) (mp_row_cursor:MPPtrMap->Z->Z->Z->Z->Z->Z->Z)
 (mp_output_cursor:Z->Z->Z)
 (mp_pixel_before:MPFloatMap->MPPtrMap->MPOutput->Z->Z->Z->Z->Z->Z->Z->Z->Z->fp32->fp32->MPOutput)
 (mp_pass_partial:MPFloatMap->MPPtrMap->MPOutput->Z->Z->Z->Z->Z->Z->Z->fp32->fp32->MPOutput) */\n'''
                prefix+='''\nvoid qcp_assert(int c) /*@ Require c!=0 && emp Ensure emp */;
#define assert(x) qcp_assert(x)
'''
                if isa=='rvv':
                    prefix+='\n/*@ Import Coq Require Import KernelRvv.Types */\n'
                if isa=='neon':prefix+='\n/*@ Import Coq Require Import KernelNeon.Types */\n'
                text=prefix+'\n'+sig+'\n'+(CONTRACT if isa=='neon'else rvv_contract(vlen))+'\n'+body+'\n'
                assert tokens(extract(text,name)[1])==tokens(raw_body)
                (d/'annotations.json').write_text(json.dumps(cuts,indent=2)+'\n')
                (d/'kernel.in.c').write_text(text)
                execute(ns+'-cpp',[p['gcc']['path'],'-E','-P','-CC','-nostdinc','-I',hdr.parent,
                    d/'kernel.in.c','-o',d/'kernel.c'])
                od=d/'goals';od.mkdir()
                if isa=='rvv':
                    # W22's allocation view, with the unified header's capacity.
                    (od/'Types.v').write_text(rvv_types(vlen))
                else:(od/'Types.v').write_text(neon_types())
                cmd=[p['env_exec']['path'],'qcp','--arch=64','--endian=little','--no-float-finite-vc',
                    '--no-exec-info','--input-file='+str(d/'kernel.c'),'--coq-output-dir='+str(od),
                    '--coq-logic-path=Kernel'+ns,'-slp',str(st),'c05_kernel']
                if parse_only:cmd+=['-s','1']
                execute(ns+'-qcp',cmd)
                s['units'].append(dict(isa=isa,VLEN=vlen,contract_exact=True,body_tokens_unchanged=True,
                    parsed=True,body_verified=False))
        return s
    finally:(rd/'status.json').write_text(json.dumps(s,indent=2)+'\n')

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('--run-dir',type=Path,required=True)
    a.add_argument('--execute',action='store_true');a.add_argument('--jobs',type=int,default=32)
    a.add_argument('--isa',choices=['both','neon','rvv'],default='both')
    args=a.parse_args();assert args.jobs==32;pkg=Path(__file__).resolve().parents[1]
    s=run(pkg,args.run_dir.resolve(),__import__('paths').ledger(pkg),not args.execute,args.isa)
    print(json.dumps({k:v for k,v in s.items()if k!='commands'}));raise SystemExit(3)
