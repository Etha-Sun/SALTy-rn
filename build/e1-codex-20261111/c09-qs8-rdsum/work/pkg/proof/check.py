#!/usr/bin/env python3
"""Fresh, fail-closed E1 replay. Zero requires every gate and every actual C-body VC."""
import argparse,concurrent.futures as cf,hashlib,json,os,re,shutil,subprocess,sys,time,traceback
from pathlib import Path
from environment import repo_root
from lib.c_body_audit import check_closure, function_defs, callees
P=Path(__file__).resolve().parents[1];R=repo_root(P)
START=time.monotonic();G=[];REC=[];D=None
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def gate(name,ok,detail=None):
 G.append(dict(name=name,ok=bool(ok),detail=detail));print(('PASS 'if ok else 'FAIL ')+name,flush=True)
 if not ok:raise RuntimeError(name+': '+str(detail))
def run(name,cmd,limit=7200,cwd=None,expected=0):
 cmd=list(map(str,cmd));t=time.monotonic();cwd=Path(cwd or P);env=dict(os.environ,VEKTO_REPO=str(R),RVV_PTR_LOWER_REPO=str(R))
 try:r=subprocess.run(cmd,cwd=cwd,env=env,capture_output=True,text=True,timeout=limit);rc,log=r.returncode,r.stdout+r.stderr
 except subprocess.TimeoutExpired as e:rc,log=124,str(e)
 (D/'logs'/(name+'.log')).write_text(log);REC.append(dict(label=name,command=cmd,cwd=str(cwd),rc=rc,expected_rc=expected,seconds=time.monotonic()-t));gate(name,rc==expected,dict(rc=rc,expected=expected));return rc
def py(name,script,*args,**kw):return run(name,[sys.executable,P/'proof'/script,*args],**kw)
def assumptions(name,files,minimum=1):
 allow={x.split('#')[0].strip().split()[0]for x in(P/'proof/assumptions-allowlist.txt').read_text().splitlines()if x.split('#')[0].strip()};seen=set();blocks=0
 for p in files:
  active=False
  for l in Path(p).read_text().splitlines():
   if l.startswith('Axioms:'):active=True;blocks+=1
   elif l.startswith('Closed under the global context'):active=False;blocks+=1
   elif l.startswith('Warning:'):active=False
   elif active:
    m=re.match(r'^(\S+)\s*:',l)
    if m:seen.add(m[1])
 printed=set(seen);canonical=set()
 for symbol in printed:
  matches=[name for name in allow if '.' not in symbol and name.endswith('.'+symbol)]
  canonical.add(matches[0] if symbol not in allow and len(matches)==1 else symbol)
 seen=canonical
 gate(name,blocks>=minimum and not(seen-allow) and not any('addr_of_arrow_field_inv' in name for name in printed),dict(blocks=blocks,printed=sorted(printed),seen=sorted(seen),unexpected=sorted(seen-allow)))
def b1(name,path):
 py(name,'lib/scan_goal.py',path)
 text=(D/'logs'/(name+'.log')).read_text()
 m=re.search(r'TOTAL: (\d+) VCs, (\d+) LHS atoms examined, (\d+) VCs with duplicate-address LHS',text)
 gate(name+'-result',bool(m)and int(m[1])>0 and int(m[2])>0 and int(m[3])==0,text[-300:])
def qcp(name,input,out,ns,strategies=False,limit=3600):
 out.mkdir(parents=True,exist_ok=False);cmd=['timeout','--kill-after=5s',str(limit),'prlimit','--as=34359738368','--',R/'.local/qcp/env-exec.sh','qcp','--arch=64','--endian=little','--no-exec-info','--input-file='+str(input),'--coq-output-dir='+str(out),'--coq-logic-path='+ns]
 if strategies:cmd+=['-slp',P/'proof/c/ReadMap','RdsumStrategies']
 run(name,cmd,limit+30)
def main():
 global D
 a=argparse.ArgumentParser(description=__doc__);a.add_argument('--jobs',type=int,default=32);a.add_argument('--run-dir',required=True);args=a.parse_args();assert args.jobs==32
 D=Path(args.run_dir).resolve()
 if D.exists()and any(D.iterdir()):raise ValueError('run directory must be empty')
 D.mkdir(parents=True,exist_ok=True);(D/'logs').mkdir();error=None;passed=False
 try:
  ledger=json.load(open(P/'ledger.json'))
  for n,h in ledger['package_files'].items():gate('identity-package:'+n,sha(P/n)==h)
  for n,h in ledger['external_files'].items():gate('identity-external:'+n,sha(R/n)==h)
  gate('library-manifest',sha(R/ledger['library']/'SHA256SUMS')==ledger['library_manifest_sha256'])
  run('library-files',['sha256sum','--check','SHA256SUMS'],cwd=R/ledger['library'],limit=300)
  gate('compilation-flags',ledger['compilation']['flags']==['-O2','-DNDEBUG','-ffp-contract=off','-static'])
  gate('allowlist-exact',sha(P/'proof/assumptions-allowlist.txt')==sha(R/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt'))
  for f in list((P/'proof/coq').rglob('*.v'))+list((P/'spec/coq').glob('*.v'))+list((P/'proof/checked').rglob('*.v'))+list((P/'proof/witness').glob('*.v'))+[P/'proof/c/ReadMap/rdsum_strategy_proof.v']:
   text=re.sub(r'\(\*.*?\*\)','',f.read_text(),flags=re.S);gate('proof-source:'+str(f.relative_to(P)),not re.search(r'\b(Admitted|admit|Abort|Axiom|Parameter|Conjecture|timeout)\b|addr_of_arrow_field_inv',text))
  gate('frozen-original-A',sha(P/'impl/qs8-rdsum.A-neon.c')=='63798158b69457fe965a29a3b3371fa3dd7785c13182b75aa4b9c09704dd4d20')
  py('l1','l1/audit.py','--jobs','32','--run-dir',D/'l1')
  tool=P/'tools/rvv_ptr_lower/rvv_ptr_lower.py';lib=R/ledger['library']
  py('prepare-neon','prepare_neon.py','--run-dir',D/'neon-prep',expected=3)
  run('lower-rvv',[sys.executable,tool,P/'impl/qs8-rdsum.Bopt-rvv.c','--config',P/'tools/rvv_ptr_lower/config.json','--out-dir',D/'lower-rvv'])
  shutil.copy2(D/'neon-prep/native/qcp_floor_u64_host.h',D/'neon-prep/xc/qcp_floor_u64_host.h')
  nt=(D/'neon-prep/xc/neon-original.normalized.c').read_text();(D/'neon-prep/xc/native.c').write_text('#include "qcp_neon_ptr_ops.h"\n#include "qcp_floor_u64_host.h"\n'+nt[nt.index('void test_neon('):])
  py('original-C-QEMU','difftest/run.py','--jobs','32','--run-dir',D/'original-difftest','--layout-large',limit=2400)
  def layout_values(d):
   st=json.load(open(d/'status.json'));r={x['label']:x for x in st['records']};return r
  original=layout_values(D/'original-difftest');gate('ordinary-layout-counterexample',original['layout-neon']['rc']==original['layout-rvv']['rc']==0 and 'bits=00000000'in original['layout-neon']['stdout']and 'bits=00000001'in original['layout-rvv']['stdout'])
  main_body=function_defs((P/'proof/difftest/kernel.c').read_text())['main'][1]
  gate('difftest-executes-public-helper-bodies',{'rdsum_get_i32','rdsum_put_i32','rdsum_equal_i32'}<=callees(main_body)and '#include \"public_helpers.inc\"'in(P/'proof/difftest/kernel.c').read_text())
  gate('difftest-includes-generated-copy-bodies','#include \"qcp_neon_ptr_ops.h\"'in(D/'neon-prep/xc/native.c').read_text()and '#include \"qcp_rvv_ptr_ops.h\"'in(D/'lower-rvv/qs8-rdsum.Bopt-rvv.lowered.c').read_text())
  generated_native=(D/'neon-prep/xc/native.c').read_text()
  native_definitions=function_defs(generated_native)
  native_calls=callees(native_definitions['test_neon'][1])
  gate('native-generated-helper-calls',any(n.startswith('qcp_copy_') for n in native_calls) and 'qcp_floor_u64' in native_calls)
  gate('native-generated-helpers-not-redefined',not any(n.startswith(('qcp_copy_','qcp_floor_')) for n in native_definitions) and not re.search(r'^\s*#\s*define\s+qcp_(?:copy_|floor_)',generated_native,re.M))
  gate('native-generated-floor-header','#include "qcp_floor_u64_host.h"' in generated_native and sha(D/'neon-prep/xc/qcp_floor_u64_host.h')==sha(D/'neon-prep/native/qcp_floor_u64_host.h'))
  py('lowered-helper-bodies-difftest','difftest/run.py','--jobs','32','--run-dir',D/'lowered-difftest','--lowered-neon',D/'neon-prep/xc/native.c','--lowered-rvv',D/'lower-rvv/qs8-rdsum.Bopt-rvv.lowered.c')
  py('intrinsic-model-instruction-difftest','intrinsic_difftest.py','--jobs','32','--run-dir',D/'intrinsic-difftest',limit=3600)
  py('common-library-bodies','run_common_copy.py','--jobs','32','--run-dir',D/'common-library',limit=1900)
  py('support','build_support.py','--jobs','32','--run-dir',D/'support')
  py('floor-count','check_floor.py','--jobs','32','--support',D/'support','--lowered',D/'neon-prep/xc/neon-original.normalized.c','--run-dir',D/'floor-count')
  assumptions('floor-count-assumptions',[D/'floor-count/Final.v.log'],6)
  py('strategy','build_strategy.py','--jobs','32','--support',D/'support','--run-dir',D/'strategies')
  assumptions('strategy-assumptions',[D/'strategies/rdsum_strategy_proof.v.log'],55)
  py('scalar','build_scalar.py','--jobs','32','--run-dir',D/'scalar');assumptions('scalar-assumptions',[D/'scalar/Final.v.log'],5)
  py('bridge','build_bridge.py','--jobs','32','--run-dir',D/'bridge');assumptions('bridge-assumptions',list((D/'bridge').glob('Final*.log')),1)
  py('neon-unit','gen_neon_unit.py','--full-invariants','--lowered',D/'neon-prep/xc/neon-original.normalized.c','--out-dir',D/'neon')
  run('neon-preprocess',['cc','-E','-CC','-P',D/'neon/kernel.c','-o',D/'neon/flat.c'])
  py('neon-contracts','audit_contracts.py','--isa','neon','--unit',D/'neon/flat.c','--out',D/'neon-contracts.json')
  selected_decl=next(line for line in(lib/'neon/neon_contracts.h').read_text().splitlines()if line.startswith('void qcpo_vextq_s32(')and '/*@ With' in line)
  normalized_unit=re.sub(r'\s+','',(D/'neon/flat.c').read_text())
  gate('neon-default-vext-selection',normalized_unit.count(re.sub(r'\s+','',selected_decl))==2 and hashlib.sha256(selected_decl.encode()).hexdigest()==ledger['proof_frontend_selection']['qcpo_vextq_s32']['declaration_sha256'])
  py('floor-contract','audit_contracts.py','--isa','common','--unit',D/'neon/flat.c','--out',D/'floor-contract.json')
  qcp('neon-body',D/'neon/flat.c',D/'neon/qcp','RdsumNeon',True)
  py('neon-full-VC_Correct','replay_neon_checked.py','--jobs','32','--support',D/'support','--strategies',D/'strategies','--unit',D/'neon','--run-dir',D/'neon-proof')
  assumptions('neon-assumptions',[D/'neon-proof/Final.v.log'],len(re.findall(r'^Axiom proof_of_', (D/'neon/qcp/flat_goal.v').read_text(), re.M)))
  b1('B1-neon',D/'neon/qcp/flat_goal.v')
  for v in (128,256,512):
   U=D/f'rvv-{v}';py(f'rvv-unit-{v}','gen_rvv_unit.py','--vlen',v,'--lowered',D/'lower-rvv/qs8-rdsum.Bopt-rvv.lowered.c','--out-dir',U)
   run(f'rvv-preprocess-{v}',['cc','-E','-CC','-P',U/'kernel.c','-o',U/'flat.c']);py(f'rvv-contracts-{v}','audit_contracts.py','--isa','rvv','--vlen',v,'--unit',U/'flat.c','--out',D/f'rvv-contracts-{v}.json')
   qcp(f'rvv-body-{v}',U/'flat.c',U/'qcp',f'RdsumRvv{v}',True,900)
   py(f'rvv-full-VC_Correct-{v}','replay_rvv_checked.py','--jobs','32','--support',D/'support','--strategies',D/'strategies','--unit',U,'--vlen',v,'--run-dir',D/f'rvv-proof-{v}')
   assumptions(f'rvv-assumptions-{v}',[D/f'rvv-proof-{v}/Final.v.log'],163);b1(f'B1-rvv-{v}',U/'qcp/flat_goal.v')
   public=D/f'public-{v}';public.mkdir();py(f'public-unit-{v}','gen_public.py','--vlen',v,'--rvv-contract',U/'contract.txt','--out',public/'public.c')
   qcp(f'public-body-{v}',public/'public.c',public/'qcp',f'RdsumPublic{v}',False,300)
   py(f'public-full-VC_Correct-{v}','build_public.py','--jobs','32','--support',D/'support','--unit',public/'qcp','--vlen',v,'--run-dir',D/f'public-proof-{v}')
   assumptions(f'public-assumptions-{v}',[D/f'public-proof-{v}/Final.v.log'],7)
   py(f'public-entry-witness-{v}','build_witness.py','--jobs','32','--vlen',v,'--support',D/'support','--unit',public/'qcp','--run-dir',D/f'witness-{v}')
   assumptions(f'witness-assumptions-{v}',[D/f'witness-{v}/Witness.v.log'],1)
  b1('B1-all-actual-goals',D)
  closure=[check_closure(P,D,lib,v)for v in (128,256,512)]
  (D/'call-closure.json').write_text(json.dumps(closure,indent=2)+'\n')
  gate('call-closure',True,closure)
  gate('source-identities-at-completion',all(sha(P/n)==h for n,h in ledger['package_files'].items()) and all(sha(R/n)==h for n,h in ledger['external_files'].items()))
  passed=True
 except Exception as e:error=str(e);(D/'logs/error.log').write_text(traceback.format_exc());print(error,flush=True)
 finally:
  st=dict(schema='vekto-check-status-v2',command=[sys.executable,*sys.argv],cwd=str(Path.cwd()),package=str(P),run_dir=str(D),jobs=32,passed=passed,partial=not passed,whole_kernel_verified=passed,rc=0 if passed else 1,error=error,gates=G,records=REC,seconds=time.monotonic()-START,check_py_sha256=sha(Path(__file__)),ledger_sha256=sha(P/'ledger.json'))
  (D/'status.json').write_text(json.dumps(st,ensure_ascii=False,indent=2)+'\n')
 return 0 if passed else 1
if __name__=='__main__':sys.exit(main())
