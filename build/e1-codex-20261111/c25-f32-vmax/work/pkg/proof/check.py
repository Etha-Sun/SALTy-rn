#!/usr/bin/env python3
"""Fresh complete conditional kernel replay. A counterexample remains the primary result."""
import argparse,json,hashlib,sys,shutil,subprocess,os,time,resource,re
from pathlib import Path
from datetime import datetime,timezone
from environment import PKG,ROOT,LIB,ENV
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--jobs',type=int,default=32,choices=[8,32]);ap.add_argument('--run-dir',type=Path,required=True)
a=ap.parse_args();rd=a.run_dir.resolve();assert not rd.exists() or not any(rd.iterdir())
rd.mkdir(parents=True,exist_ok=True);started=time.monotonic()
status=dict(argv=[sys.executable,*sys.argv],jobs=a.jobs,partial=True,passed=False,rc=3,whole_kernel_verified=False,commands=[],gates={},started_utc=datetime.now(timezone.utc).isoformat())
def save():
 status['seconds']=time.monotonic()-started;(rd/'status.json').write_text(json.dumps(status,indent=2)+'\n')
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def run(label,argv,seconds=900,mem=32*1024**3):
 cmd=['timeout',str(seconds),'prlimit','--as='+str(mem),'--',*map(str,argv)]
 t=time.monotonic();p=subprocess.run(cmd,cwd=rd,capture_output=True,text=True,env=dict(os.environ,VEKTO_ROOT=str(ROOT),RVV_PTR_LOWER_REPO=str(ROOT)))
 (rd/(label+'.log')).write_text(p.stdout+p.stderr)
 status['commands'].append(dict(label=label,argv=cmd,cwd=str(rd),rc=p.returncode,seconds=time.monotonic()-t,timeout_seconds=seconds,memory_bytes=mem,maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss));save()
 if p.returncode:raise RuntimeError(f'{label}: rc={p.returncode}; {rd/(label+".log")}')
 return p
flags=json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
rv=rd/'coq/VektoRvv';nl=rd/'coq/NeonLib';own=rd/'coq/C25'
base=['-Q',rv,'VektoRvv','-Q',nl,'NeonLib','-Q',own,'C25','-Q',rd/'coq/C25Strategies','C25Strategies','-Q',rd/'coq/C25NeonStrategies','C25NeonStrategies']
def coq(label,file,extra=()):return run(label,[ENV,*flags,*base,*extra,file],seconds=900)
try:
 ledger=json.loads((PKG/'ledger.json').read_text())
 for file,digest in ledger['package_sha256'].items():assert sha(PKG/file)==digest,file
 for file,digest in ledger['library_sha256'].items():assert sha(LIB/file)==digest,file
 for file,digest in ledger['external_sha256'].items():assert sha(ROOT/file)==digest,file
 for name,digest in ledger['system_tool_sha256'].items():assert sha(Path(shutil.which(name)).resolve())==digest,name
 for file,blob in ledger['source_git_blobs'].items():assert hashlib.sha1(b'blob '+str((PKG/file).stat().st_size).encode()+b'\0'+(PKG/file).read_bytes()).hexdigest()==blob,file
 for p in (PKG/'proof/coq').glob('*.v'):
  assert not re.search(r'\b(?:Admitted|Axiom|Parameter|addr_of_arrow_field_inv)\b',p.read_text()),p
  assert not re.search(r'\btimeout\s+\d',p.read_text()),p
 status['gates']['identity']=True
 print('Pinned sources, rule tool, library and external toolchain checked.',flush=True)
 for d in [rv,nl,own]:d.mkdir(parents=True)
 for name in ['RvvModel','RvvNan']:
  (rv/(name+'.v')).write_bytes((LIB/f'rvv/{name}.v').read_bytes());coq('library-'+name,rv/(name+'.v'))
 for name in ['NeonLib','NeonLibFacts','NeonLibLengths']:
  (nl/(name+'.v')).write_bytes((LIB/f'neon/{name}.v').read_bytes());coq('library-'+name,nl/(name+'.v'))
 for name in ['FloatBridge','FloatOrder','CompareBridge','LaneBridge','KernelModel','Memory','NeonLists','Observation','SpecMemory','Witness']:
  shutil.copyfile(PKG/f'proof/coq/{name}.v',own/(name+'.v'));coq('model-'+name,own/(name+'.v'))
 run('strategies',['python3',PKG/'proof/attempt_vcs.py',rd,'prepare','--jobs',a.jobs])
 status['commands']+=json.loads((rd/'strategy-status.json').read_text())['commands']
 # Only the package's immutable rule tool is called.
 tool=PKG/'tools-vendor/rvv_ptr_lower/rvv_ptr_lower.py'
 nd,rr=rd/'lower-neon',rd/'lower-rvv';nd.mkdir();rr.mkdir()
 (nd/'prelude.h').write_text((PKG/'contracts/neon_prelude.h.in').read_text().replace('@LIB@',str(LIB)))
 (nd/'unit.c').write_text('#include "prelude.h"\n#include "'+str(PKG/'impl/f32-vmax.A-neon.c')+'"\n')
 run('neon-cpp',['gcc','-E','-P','-CC','-nostdinc',nd/'unit.c','-o',nd/'unit.i'])
 run('lower-neon',['python3',tool,nd/'unit.i','--isa','neon','--preprocessed','--config',tool.parent/'config-neon-xc.json','--entry','test_neon','--out-dir',nd])
 run('lower-rvv',['python3',tool,PKG/'impl/f32-vmax.Bopt-rvv.c','--isa','rvv','--entry','test_rvv','--out-dir',rr])
 for p in [nd/'unit.lowering.json',rr/'f32-vmax.Bopt-rvv.lowering.json']:assert not json.loads(p.read_text()).get('rejections')
 run('original-counterexample',['python3',PKG/'difftest/run_originals.py',rd/'originals'],seconds=900)
 run('originals-generated-regression',['python3',PKG/'difftest/run_regression.py',rd/'regression',nd,rr],seconds=900)
 for sub in ['originals','regression']:
  ss=json.loads((rd/sub/'status.json').read_text());assert ss['passed'] and not ss['partial'];status['commands']+=ss['commands']
  for command in ss['commands']:
   if 'cc' in command['argv']:assert '-ffp-contract=off' in command['argv'] and '-fno-fast-math' in command['argv'] and '-UNDEBUG' in command['argv']
 status['gates']['c_qemu_original_counterexample_and_regression']=True
 for side in ['neon','128','256','512']:
  u=rd/side;source=nd/'unit.normalized.c' if side=='neon' else rr/'f32-vmax.Bopt-rvv.lowered.c'
  run('unit-'+side,['python3',PKG/'proof/gen_unit.py',side,source,u])
  layout='C25NeonLayout' if side=='neon' else 'C25Layout'+side
  coq('layout-'+side,u/'layout/Layout.v',['-Q',u/'layout',layout])
  run('cpp-'+side,['gcc','-E','-P','-CC','-nostdinc',u/'kernel.c','-o',u/'flat.c'])
  args=[ENV,'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(u/'flat.c'),'--coq-output-dir='+str(u/'qcp'),'--coq-logic-path=C25'+side,'-slp',PKG/'proof/strategies','C25Strategies']
  if side=='neon':args+=['-slp',LIB/'neon/strategies','C25NeonStrategies']
  run('qcp-'+side,args,mem=64*1024**3)
 for v in [128,256,512]:
  u=rd/f'spec{v}'
  run('unit-spec'+str(v),['python3',PKG/'proof/gen_spec_unit.py',v,rd/'neon/kernel.c',rd/str(v)/'kernel.c',u])
  run('qcp-spec'+str(v),[ENV,'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(u/'kernel.c'),'--coq-output-dir='+str(u/'qcp'),'--coq-logic-path=C25spec'+str(v),'-slp',PKG/'proof/strategies','C25Strategies'],mem=64*1024**3)
 run('contracts',['python3',PKG/'proof/contract_gate.py',rd]);status['gates']['contract_equality_and_mutations']=True
 audits=['Require C25Strategies.c25_array_strategy_proof C25Strategies.c25_compare_array_strategy_proof C25NeonStrategies.neon_array_strategy_proof.','Require C25.KernelModel C25.LaneBridge C25.NeonLists C25.Observation C25.Witness.','Print Assumptions C25.KernelModel.max_values_cross_isa.','Print Assumptions C25.LaneBridge.original_nan_counterexample.','Print Assumptions C25.NeonLists.neon_extend.','Print Assumptions C25.Observation.neon_rvv_outputs_related.','Print Assumptions C25.Witness.spec_witness.']
 for namespace,name,count in [('C25Strategies','c25_array',11),('C25Strategies','c25_compare_array',4),('C25NeonStrategies','neon_array',10)]:
  audits += [f'Print Assumptions {namespace}.{name}_strategy_proof.{name}_strategy{i}_correctness.' for i in range(1,count+1)]
 status['units']={} 
 for side in ['neon','128','256','512','spec128','spec256','spec512']:
  u=rd/side;ns='C25'+side;stem='kernel' if side.startswith('spec') else 'flat'
  scan=run('b1-'+side,['python3',PKG/'proof/scan_goal.py',u/f'qcp/{stem}_goal.v'])
  assert '0 VCs with duplicate-address LHS' in scan.stdout
  run('prove-'+side,['python3',PKG/'proof/attempt_vcs.py',rd,side,'--jobs',a.jobs],seconds=3600)
  ps=json.loads((u/'proofs/status.json').read_text());assert ps['total']==ps['proved'] and not ps['partial']
  names=re.findall(r'^Axiom proof_of_(\w+)\s*:',(u/f'qcp/{stem}_goal.v').read_text(),re.M)
  assert len(names)==ps['total'];status['units'][side]=dict(total=ps['total'],proved=ps['proved']);status['commands']+=ps['commands']
  extra=['-Q',u/'qcp',ns,'-Q',u/'proofs',ns+'VC']
  if not side.startswith('spec'):extra+=['-Q',u/'layout','C25NeonLayout' if side=='neon' else 'C25Layout'+side]
  final=[f'Require {ns}.{stem}_goal.']+[f'Require {ns}VC.VC{i:03}.' for i in range(len(names))]+[f'Module Checked : {ns}.{stem}_goal.VC_Correct.','Include C25Strategies.c25_array_strategy_proof.']
  if side=='neon':final+=['Include C25NeonStrategies.neon_array_strategy_proof.']
  if side.startswith('spec'):final+=['Include C25Strategies.c25_compare_array_strategy_proof.']
  final += [f'Include {ns}VC.VC{i:03}.' for i in range(len(names))]+['End Checked.']
  finalfile=u/'Closure.v';finalfile.write_text('\n'.join(final)+'\n');coq('closure-'+side,finalfile,extra)
  audit=u/'Assumptions.v';audit.write_text('\n'.join([f'Require {ns}VC.VC{i:03}.' for i in range(len(names))]+[f'Print Assumptions {ns}VC.VC{i:03}.proof_of_{name}.' for i,name in enumerate(names)])+'\n')
  p=coq('assumptions-'+side,audit,extra)
  allowed={x.split('#')[0].strip() for x in (ROOT/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if x.split('#')[0].strip()}
  unknown=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',p.stdout+p.stderr,re.M))-{'Axioms'}-allowed;assert not unknown,unknown
  print(side,ps['proved'],'body/caller obligations checked.',flush=True)
 (own/'Assumptions.v').write_text('\n'.join(audits)+'\n');p=coq('model-assumptions',own/'Assumptions.v')
 unknown=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',p.stdout+p.stderr,re.M))-{'Axioms'}-allowed;assert not unknown,unknown
 status.update(originals_equivalent=False,termination_proved=False,passed=True,partial=False,rc=0,whole_kernel_verified=True,conclusion='Originals inequivalent (NaN); conditional C-017 partial correctness at VLEN128/256/512.')
 status['gates']['all_bodies_closure_assumptions']=True
except Exception as e:status['error']=str(e);print(str(e),file=sys.stderr)
finally:save()
sys.exit(status['rc'])
