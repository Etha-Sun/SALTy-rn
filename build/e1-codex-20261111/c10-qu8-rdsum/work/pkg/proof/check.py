"""Fresh complete gate. Missing body certificates always leave rc nonzero.

All generated artifacts live in --run-dir. VEKTO_REPO identifies the external
configured proof environment when only pkg has been relocated.
"""
import argparse, hashlib, json, os, re, signal, subprocess, sys, time
from pathlib import Path
sys.dont_write_bytecode=True
os.environ['PYTHONDONTWRITEBYTECODE']='1'
from paths import PKG, REPO, LIB

p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,required=True);p.add_argument('--run-dir',required=True);a=p.parse_args();assert a.jobs==32
R=Path(a.run_dir).resolve();R.mkdir(parents=True,exist_ok=False)
commands=[];gates=[];blocked=[];started=time.time()
def save(rc=3):
 state=dict(jobs=a.jobs,rc=rc,partial=rc!=0,whole_kernel_verified=rc==0,
   scope='original A versus original Bopt under C-005 and C-018; QCP C-shim partial correctness',
   external_environment=str(REPO),commands=commands,gates=gates,blocked=blocked,seconds=time.time()-started)
 (R/'status.json').write_text(json.dumps(state,indent=2)+'\n')
def gate(name,passed,**kw):
 gates.append(dict(name=name,passed=bool(passed),**kw));save()
 return bool(passed)
def command(name,cmd,seconds=1800):
 cmd=list(map(str,cmd));log=R/(name+'.log');start=time.time()
 with log.open('w') as stream:
  process=subprocess.Popen(cmd,cwd=PKG,stdout=stream,stderr=subprocess.STDOUT,start_new_session=True)
  try:rc=process.wait(timeout=seconds)
  except subprocess.TimeoutExpired:
   try:os.killpg(process.pid,signal.SIGKILL)
   except ProcessLookupError:pass
   process.wait();rc=124
 commands.append(dict(name=name,command=cmd,cwd=str(PKG),rc=rc,seconds=time.time()-start,timeout_seconds=seconds,log=log.name))
 gate(name,rc==0)
 print(name,rc,flush=True)
 return rc==0
def py(name,script,*args,seconds=1800):
 return command(name,[sys.executable,PKG/'proof'/script,*args],seconds)
def cpp(name,source,target):
 return command(name,['gcc','-E','-P','-CC','-nostdinc','-I',LIB/'neon',source,'-o',target],300)
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()

save()
try:
 ledger=json.loads((PKG/'ledger.json').read_text())
 for field in ['sources']:
  assert all(digest(PKG/f)==v for f,v in ledger[field].items()),field
 assert all(digest(PKG/f)==v for f,v in ledger['tools']['pinned_files'].items()),'tool drift'
 assert all(digest(REPO/f)==v for f,v in ledger['external_files'].items()),'external environment/generator drift'
 assert all(digest(LIB/f)==v['sha256'] for f,v in ledger['library']['headers'].items()),'contract drift'
 assert digest(LIB/'SHA256SUMS')==ledger['library']['manifest_sha256'],'library manifest drift'
 for row in (LIB/'SHA256SUMS').read_text().splitlines():
  if row.strip():
   expected,name=row.split(maxsplit=1)
   assert digest(LIB/name.lstrip('*'))==expected,'library file drift: '+name
 if ledger.get('package_files'):
  assert all(digest(PKG/f)==v for f,v in ledger['package_files'].items()),'package source drift'
 assert ledger['variant'] is None
 assert not (PKG/'variants').exists(),'rejected repair must be outside delivery package'
 assert ledger['compatibility_rewrites'][0]['user_approved'] is True
 gate('frozen-sources-tools-library-approval',True)
 command('coq-version',[REPO/'.local/qcp/env-exec.sh','coqc','--version'],120)
 gate('coq-version-8.20.1','8.20.1' in (R/'coq-version.log').read_text())
 available=int(re.search(r'^MemAvailable:\s+(\d+)',Path('/proc/meminfo').read_text(),re.M)[1])*1024
 assert available>=32*16*1024**3,'shared pool needs 512 GiB aggregate budget before jobs32 proof batches'
 gate('aggregate-memory-budget',True,available_bytes=available,workers=32,coqc_address_space_bytes=16*1024**3)

 source=R/'source-replay'
 if not py('source-replay','prepare_original.py','--jobs',32,'--run-dir',source):raise RuntimeError('source replay failed')
 signed=source/'neon.signed.c'
 py('real-kernel-public-helper-difftest','difftest/run_original.py','--jobs',32,'--run-dir',R/'native','--signed-input',signed,'--counterexample',seconds=3600)
 py('intrinsic-model-instruction-difftest','intrinsic_difftest.py','--jobs',32,'--run-dir',R/'intrinsic',seconds=3600)
 py('original-integer-counts','build_counts.py','--jobs',32,'--run-dir',R/'counts')
 py('actual-helper-origin','audit_math_origin.py','--jobs',32,'--run-dir',R/'helper-origin')
 py('actual-helper-bodies','build_neon_math.py','--jobs',32,'--run-dir',R/'helper-proof')
 py('window-strategy','build_strategy.py','--jobs',32,'--run-dir',R/'window-strategy')
 py('neon-strategy','build_neon_strategy.py','--jobs',32,'--run-dir',R/'neon-strategy')
 py('published-neon-strategy','build_published_neon_strategy.py','--jobs',32,'--run-dir',R/'published-neon-strategy')
 py('published-common-floor','run_common_copy.py','--jobs',32,'--run-dir',R/'common-floor',seconds=1800)
 layouts=[('Neon',LIB/'neon/neon_types.h')]+[(str(v),LIB/f'rvv/rvv_contracts_vlen{v}.h') for v in [128,256,512]]
 for label,header in layouts:
  target=R/('layout-'+label+'.v')
  if py('layout-'+label,'gen_layout.py',header,target):
   gate('layout-source-'+label,target.read_bytes()==(PKG/f'proof/coq/Layout{label}/Layout.v').read_bytes())

 gen=R/'rvv-generation'
 rvv_ready=py('rvv-generation','generate_bopt.py','--jobs',32,'--run-dir',gen)
 goals=[]
 # floor is owned by the shared-library maintainer; no local stand-in is permitted.
 floor_root=LIB
 floor_header=floor_root/'common/common_contracts.h'
 floor_ready=floor_header.exists() and bool(re.search(r'\bfloor\s*\(',floor_header.read_text()))
 if not floor_ready:
  blocked.append(dict(name='published-common-floor-contract',expected=str(floor_header),reason='awaiting shared-library maintainer release; original A cannot generate its full interface'))
  save()
 neon_frontend_block=False
 for v in [128,256,512]:
  V=R/str(v);V.mkdir()
  body=V/'rvv-body';bridge=V/'bridge-body';neon=V/'neon-body'
  if rvv_ready:
   goal=gen/str(v)/'out/bopt_goal.v';goals.append(goal)
   py(f'contracts-rvv{v}','audit_contracts.py','--isa','rvv','--vlen',v,'--unit',gen/str(v)/'source/bopt.c','--out',V/'rvv-contracts.json')
   py(f'body-rvv{v}','build_bopt.py','--jobs',32,'--vlen',v,'--timeout',600,'--goals',goal,'--run-dir',body,seconds=3600)
  ns=V/'neon-source'
  ns_ready=py(f'source-neon{v}','gen_neon.py','--vlen',v,'--out',ns,'--signed-input',signed)
  if ns_ready:
   py(f'contracts-neon{v}','audit_contracts.py','--isa','neon','--unit',ns/'neon.c','--out',V/'neon-contracts.json')
   if floor_ready and not neon_frontend_block and cpp(f'cpp-neon{v}',ns/'neon.c',ns/'neon.i'):
    if py(f'generate-neon{v}','run_qcp.py','--input',ns/'neon.i','--run-dir',V/'neon-goal','--namespace',f'Neon{v}'):
     goal=V/'neon-goal/neon_goal.v';goals.append(goal)
     py(f'body-neon{v}','build_neon.py','--jobs',32,'--vlen',v,'--timeout',600,'--goals',goal,'--run-dir',neon,seconds=7200)
    else:
     error=(V/'neon-goal/qcp.log').read_text()
     if 'argument type is fp64' in error and 'argument type should be Z' in error:
      neon_frontend_block=True
      blocked.append(dict(name='QCP-fp64-to-int',reason='published floor return is incorrectly passed to signed_last_nbits; well-typed original-A goals cannot be generated',reproduction=str(V/'neon-goal/qcp.log')))

  bs=V/'bridge-source'
  if py(f'source-public{v}','gen_bridge.py','--vlen',v,'--out',bs) and cpp(f'cpp-public{v}',bs/'bridge.c',bs/'bridge.i'):
   if v==128:gate('archived-public-spec', (PKG/'spec.c').read_bytes()==(bs/'bridge.c').read_bytes())
   if py(f'generate-public{v}','run_qcp.py','--input',bs/'bridge.i','--run-dir',V/'bridge-goal','--namespace',f'Bridge{v}'):
    goal=V/'bridge-goal/bridge_goal.v';goals.append(goal)
    if py(f'public-proof{v}','build_neon.py','--jobs',32,'--vlen',v,'--unit-name','bridge','--goals',goal,'--run-dir',bridge):
     py(f'public-pre-nonempty{v}','build_witness.py','--jobs',32,'--vlen',v,'--support',bridge,'--unit',V/'bridge-goal','--run-dir',V/'witness')
     py(f'math-loop-support{v}','build_reuse.py','--jobs',32,'--support',bridge,'--run-dir',V/'math-support')
  if all((d/'assumptions.json').exists() for d in [body,bridge,neon]):
   py(f'typed-public-link{v}','audit_links.py','--vlen',v,
     '--neon-source',ns/'neon.c','--bopt-source',gen/str(v)/'source/bopt.c','--bridge-source',bs/'bridge.c',
     '--neon-certificate',neon,'--bopt-certificate',body,'--bridge-certificate',bridge,'--out',V/'links.json')
  else:
   blocked.append(dict(name=f'complete-body-link-{v}',reason='all three typed certificates must be present'))
 if goals:
  if command('B1',[sys.executable,PKG/'tools/audit/scan_goal.py',*goals],300):
   line=(R/'B1.log').read_text().splitlines()[-1]
   gate('B1-no-duplicate-address',bool(re.search(r', 0 VCs with duplicate-address LHS in',line)),summary=line)
 logs=list(R.glob('*/witness/Witness.v.log'))+list(R.glob('*/math-support/*.log'))
 logs=[x for x in logs if 'Axioms:' in x.read_text() or 'Closed under the global context' in x.read_text()]
 if logs:py('witness-support-assumptions','audit_assumptions.py','--out',R/'support-assumptions.json',*logs)
 gate('external-inputs-unchanged',all(digest(REPO/f)==v for f,v in ledger['external_files'].items()))
 if ledger.get('package_files'):gate('package-inputs-unchanged',all(digest(PKG/f)==v for f,v in ledger['package_files'].items()))
 complete=not blocked and all(g['passed'] for g in gates)
 save(0 if complete else 3)
 raise SystemExit(0 if complete else 3)
except Exception as error:
 blocked.append(dict(name='gate-error',reason=str(error)));save(1);raise
