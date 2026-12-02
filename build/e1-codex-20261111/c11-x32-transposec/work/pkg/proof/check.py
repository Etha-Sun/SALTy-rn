#!/usr/bin/env python3
"""Replay the pinned complete NEON/RVV proof and native differential gate.
The run directory must be empty and outside pkg. Preflight-only is partial (3).
"""
import argparse,hashlib,json,re,subprocess,sys,time
from pathlib import Path
PKG=Path(__file__).resolve().parents[1]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--jobs',type=int,required=True);ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--preflight-only',action='store_true');a=ap.parse_args();assert a.jobs==32
 d=a.run_dir.resolve();assert not d.is_relative_to(PKG),'Use a run directory outside pkg';assert not d.exists() or not any(d.iterdir());d.mkdir(parents=True,exist_ok=True)
 status=dict(command=sys.argv,jobs=a.jobs,partial=True,proof_complete=False,rc=1,checks=[],missing=['Complete NEON VC_Correct','Complete RVV VLEN128/256/512 VC_Correct','Public caller and joint recursive closure'])
 def save():
  p=d/'status.tmp';p.write_text(json.dumps(status,ensure_ascii=False,indent=2)+'\n');p.replace(d/'status.json')
 def step(cmd,tag,allowed):
  cmd=list(map(str,cmd));t=time.monotonic()
  with (d/(tag+'.log')).open('w') as log:r=subprocess.run(cmd,cwd=PKG,stdout=log,stderr=subprocess.STDOUT,text=True)
  status['checks'].append(dict(name=tag,command=cmd,rc=r.returncode,seconds=round(time.monotonic()-t,3)));save();assert r.returncode in allowed,tag
 try:
  ledger=json.loads((PKG/'ledger.json').read_text());ledger_sha=sha(PKG/'ledger.json');status['ledger_sha256']=ledger_sha
  assert ledger['library']=='intrinsics-v1.6.6' and ledger['tool']=='rvv_ptr_lower 1.21.0'
  assert sha(PKG/'contracts/unified/SHA256SUMS')=='27623ca91efdc62e9db33c2dad5bed71fd4fceab478b3bcbd881ed66da60dc09'
  def inventory():return {f.relative_to(PKG).as_posix() for f in PKG.rglob('*') if f.is_file() and f.name!='ledger.json' and '__pycache__' not in f.parts and f.suffix not in ('.vo','.vos','.vok','.glob')}
  assert inventory()==set(ledger['pins']),'Unpinned or missing package source'
  def package_pins(override={}):
   for relative,digest in ledger['pins'].items():
    p=PKG/relative;assert p.resolve().is_relative_to(PKG)
    assert hashlib.sha256(override.get(relative,p.read_bytes())).hexdigest()==digest,relative
  package_pins()
  for line in (PKG/'contracts/unified/SHA256SUMS').read_text().splitlines():
   if not line.strip():continue
   digest,relative=line.split(maxsplit=1);relative=Path(relative.lstrip('*')).as_posix();p=PKG/'contracts/unified'/relative
   if relative in ledger.get('library_omitted_metadata',[]):
    assert relative=='rvv/v16_inventory.json' and not p.exists();continue
   assert p.resolve().is_relative_to(PKG/'contracts/unified');assert sha(p)==digest,relative
  relative='contracts/unified/neon/neon_contracts.h';h=(PKG/relative).read_bytes()
  try:package_pins({relative:bytes([h[0]^1])+h[1:]})
  except AssertionError:pass
  else:raise AssertionError('Mutated contract accepted by the package validator')
  for p in PKG.rglob('*'):
   if p.is_file() and p.suffix in ('.c','.h','.patch'):assert not re.search('[\u3400-\u9fff]',p.read_text()),'Chinese in C/header/patch: '+str(p)
  status['checks'].append(dict(name='package-and-canonical-pins',rc=0,contract_mutation_rejected=True));save()
  step([sys.executable,PKG/'proof/run_lowering.py','--jobs','32','--run-dir',d/'lowering'],'lowering',{3})
  step([sys.executable,PKG/'proof/check_strategies.py','--jobs','32','--run-dir',d/'strategies'],'strategy-soundness',{3})
  step([sys.executable,PKG/'difftest/run.py','--jobs','32','--run-dir',d/'difftest','--lowered-dir',d/'lowering/rvv','--neon-lowered-dir',d/'lowering/neon'],'native-difftest',{0})
  if a.preflight_only:status['rc']=3
  else:
   step([sys.executable,PKG/'proof/run_neon.py','--jobs','32','--run-dir',d/'neon-generation'],'neon-generation',{3})
   step([sys.executable,PKG/'proof/dev_proofs.py','--jobs','32','--coqc-timeout','600','--coqc-memory-gib','16','--goals',d/'neon-generation/qcp','--run-dir',d/'neon-proofs'],'neon-all-kernel-fields',{3})
   step([sys.executable,PKG/'proof/build_neon_certificate.py','--jobs','32','--proofs',d/'neon-proofs','--run-dir',d/'neon-certificate'],'neon-vc-correct',{3})
   s=json.loads((d/'neon-certificate/status.json').read_text());assert s['neon_vc_correct'] and s['coqc_rc']==0 and s['fields']==387
   status.update(neon_vc_correct=True,neon_fields=387);status['missing'].remove('Complete NEON VC_Correct');save()
   step([sys.executable,PKG/'proof/run_rvv.py','--jobs','32','--qcp-timeout','600','--run-dir',d/'rvv-generation'],'rvv-generation',{3})
   common=d/'neon-proofs'
   for v in [128,256,512]:
    proofs=d/'rvv-proofs'/str(v);cert=d/'rvv-certificates'/str(v)
    step([sys.executable,PKG/'proof/run_rvv_proofs.py','--jobs','32','--vlen',v,'--goals',d/'rvv-generation'/str(v)/'qcp','--common-deps',common,'--coqc-timeout','600','--run-dir',proofs],'rvv-'+str(v)+'-all-fields',{3})
    step([sys.executable,PKG/'proof/build_rvv_certificate.py','--jobs','32','--vlen',v,'--proofs',proofs,'--run-dir',cert],'rvv-'+str(v)+'-vc-correct',{3})
    s=json.loads((cert/'status.json').read_text());assert s['rvv_vc_correct'] and s['coqc_rc']==0 and s['fields']==441 and s['strategy_fields']==4
    common=proofs
   status.update(rvv_vc_correct=True,rvv_fields={str(v):441 for v in [128,256,512]});status['missing'].remove('Complete RVV VLEN128/256/512 VC_Correct');save()
   step([sys.executable,PKG/'proof/run_caller.py','--jobs','32','--models',common,'--neon-unit',d/'neon-generation/neon.c','--rvv-generation',d/'rvv-generation','--run-dir',d/'caller'],'public-caller',{3})
   step([sys.executable,PKG/'proof/compose_certificates.py','--jobs','32','--neon-proofs',d/'neon-proofs','--neon-certificate',d/'neon-certificate','--rvv-proofs',d/'rvv-proofs','--rvv-certificates',d/'rvv-certificates','--caller',d/'caller','--neon-unit',d/'neon-generation/neon.c','--rvv-generation',d/'rvv-generation','--run-dir',d/'joint-certificate'],'joint-certificate-and-recursive-check',{3})
   joint=json.loads((d/'joint-certificate/status.json').read_text());assert joint['equivalence_certificate'] and joint['joint_recursive_check'] and joint['coqchk_rc']==0
   status['missing']=[];status.update(neon_recursive_check=True,rvv_recursive_check=True,public_caller=True,joint_recursive_check=True,assumptions=joint['assumptions'],proof_complete=True,partial=False,rc=0)
  assert sha(PKG/'ledger.json')==ledger_sha,'Ledger changed during replay'
  assert inventory()==set(ledger['pins']);package_pins();status['checks'].append(dict(name='package-unchanged-after-replay',rc=0))
 except Exception as e:status.update(error=str(e),rc=1,partial=True,proof_complete=False)
 save();print(json.dumps({k:status.get(k) for k in ['rc','partial','proof_complete','neon_vc_correct','rvv_vc_correct','public_caller','joint_recursive_check','missing','error']},ensure_ascii=False));return status['rc']
if __name__=='__main__':raise SystemExit(main())
