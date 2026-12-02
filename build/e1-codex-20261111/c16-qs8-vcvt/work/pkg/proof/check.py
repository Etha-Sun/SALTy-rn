#!/usr/bin/env python3
"""Fresh complete qs8-vcvt gate; success requires every actual function-body VC."""
import argparse,hashlib,json,os,re,subprocess,sys,time
from pathlib import Path
from identity_checks import check as identity_checks
from audit import assumptions
from generate_spec import generated_bridge,generated_spec
PKG=Path(__file__).resolve().parents[1]
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',type=Path,required=True);a=ap.parse_args()
 if a.jobs!=32:ap.error('--jobs 32 required')
 rd=a.run_dir.resolve()
 if rd.exists() and any(rd.iterdir()):ap.error('fresh empty run-dir required')
 rd.mkdir(parents=True,exist_ok=True)
 st=dict(argv=[sys.executable]+sys.argv,cwd=os.getcwd(),jobs=32,partial=True,passed=False,kernel_proved=False,rc=1,gates=[],started=time.time())
 l=json.loads((PKG/'ledger.json').read_text());root=Path(l['tools']['repo_root']);lib=Path(l['library']['path'])
 def pins():
  assert digest(lib/'SHA256SUMS')=='c7b58c173bf6c367f28de348731e5244a2b9bb4300f4c2efdf711357698c843f'
  for raw,h in l['pins'].items():
   p=Path(raw) if Path(raw).is_absolute() else PKG/raw
   assert digest(p)==h,'pin drift: '+raw
  for line in (lib/'SHA256SUMS').read_text().splitlines():
   h,name=line.split(maxsplit=1);assert digest(lib/name.strip())==h,'release drift: '+name
  assert '-ffp-contract=off' in l['compile_flags']
  for p in (PKG/'proof').rglob('*.v'):
   src=re.sub(r'\(\*.*?\*\)','',p.read_text(),flags=re.S)
   assert not re.search(r'\b(?:Admitted|Axiom|Parameter|admit)\b|\btimeout\s+\d+',src),str(p)
 def gate(name,fn):
  t=time.time();fn();st['gates'].append(dict(name=name,passed=True,seconds=time.time()-t));save();print('PASS',name,flush=True)
 def save():(rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 def run(name,script,*args):
  cmd=list(map(str,[sys.executable,PKG/'proof'/script,*args]));t=time.time()
  st['active']=dict(name=name,argv=cmd,started=t);save()
  with open(rd/(name+'.log'),'wb') as out:r=subprocess.run(cmd,stdout=out,stderr=subprocess.STDOUT,cwd=PKG,timeout=7200)
  st.pop('active',None)
  st['gates'].append(dict(name=name,argv=cmd,rc=r.returncode,passed=r.returncode==0,seconds=time.time()-t));save()
  assert r.returncode==0,name+' failed; see '+str(rd/(name+'.log'))
  print('PASS',name,flush=True)
 try:
  gate('pinned-identities',pins)
  def archived_inputs():
   assert (PKG/'proof/bridge/bridge.h').read_text()==generated_bridge()
   assert (PKG/'spec.c').read_text()==generated_spec()
   for f in [*PKG.rglob('*.c'),*PKG.rglob('*.h')]:
    assert not re.search(r'^\s*#\s*include\s*"/|/\*@\s*include strategies\s*"/',f.read_text(),re.M),'absolute archived include: '+str(f)
  gate('relocatable-archived-inputs',archived_inputs)
  def ascii_sources():
   files=sorted(p for p in PKG.rglob('*') if p.is_file() and p.suffix.lower() in ['.c','.h','.patch'])
   assert files
   for f in files:assert f.read_bytes().isascii(),'non-ASCII submitted C/header/patch: '+str(f)
   (rd/'ascii-sources.json').write_text(json.dumps(dict(passed=True,files=[dict(path=str(f.relative_to(PKG)),sha256=digest(f)) for f in files]),indent=2)+'\n')
  gate('ascii-submitted-code-and-patches',ascii_sources)
  gate('original-source-coverage',lambda:identity_checks(PKG,root,lib))
  run('reproduce','reproduce.py','--run-dir',rd/'reproduce')
  run('prepare-neon','prepare_neon.py','--run-dir',rd/'prepare-neon')
  # The recorded lowered function bodies must match a fresh approved tool run.
  def lowering():
   def fn(p,name):
    s=p.read_text();s=s[s.index('void '+name+'('):];s=re.sub(r'/\*.*?\*/|//[^\n]*','',s,flags=re.S);return re.findall(r'\w+|[^\s]',s)
   assert fn(PKG/'proof/lowered/neon/unit.normalized.c','test_neon')==fn(rd/'prepare-neon/lowered/unit.normalized.c','test_neon')
   assert fn(PKG/'proof/lowered/rvv/qs8-vcvt.Bopt_fixed-rvv.lowered.c','test_rvv')==fn(rd/'reproduce/fixed-lowered/qs8-vcvt.Bopt_fixed-rvv.lowered.c','test_rvv')
  gate('fresh-lowering-identity',lowering)
  run('support','support.py','--jobs','32','--run-dir',rd/'support')
  run('strategies','prove_strategies.py','--support-dir',rd/'support','--run-dir',rd/'strategies')
  run('difftest','difftest.py','--jobs','32','--run-dir',rd/'difftest')
  units=[('neon','neon',128,rd/'prepare-neon/lowered/unit.normalized.c')]+[(f'rvv{v}','rvv',v,rd/'reproduce/fixed-lowered/qs8-vcvt.Bopt_fixed-rvv.lowered.c') for v in [128,256,512]]
  for label,side,v,src in units:run('generate-'+label,'generate_kernels.py','--side',side,'--vlen',v,'--lowered',src,'--run-dir',rd/label)
  run('generate-spec','generate_spec.py','--run-dir',rd/'spec')
  for label in [u[0] for u in units]+['spec/spec','spec/compare','spec/assert']:
   run('vcs-'+label.replace('/','-'),'prove_vcs.py','--jobs','32','--unit-dir',rd/label/'qcp','--support-dir',rd/'support','--strategy-dir',rd/'strategies','--run-dir',rd/'vcs'/label)
  run('witness','witness.py','--unit-dir',rd/'spec/spec/qcp','--support-dir',rd/'support','--run-dir',rd/'witness')
  run('audit','audit.py','--run-dir',rd)
  allow={l.split('#')[0].strip() for l in (PKG/'proof/assumptions-allowlist.txt').read_text().splitlines() if l.split('#')[0].strip()}
  def support_audit():
   # Inspect only sources that this run actually compiled. The released RVV
   # mirror also contains historical cross-check sources, which are not run targets.
   records=[]
   for p in sorted((rd/'support').glob('status-*.json')):
    records+=json.loads(p.read_text())['commands']
   for d in ['strategies','difftest']:
    records+=json.loads((rd/d/'status.json').read_text())['commands']
   witness=json.loads((rd/'witness/status.json').read_text());records.append(witness)
   audited=[]
   for record in records:
    argv=record['argv']
    if not argv[-1].endswith('.v'):continue
    f=Path(argv[-1]);count=f.read_text().count('Print Assumptions ')
    if count:
     assert record['rc']==0
     assumptions(f.with_suffix('.log').read_text(),count,allow)
     audited.append(dict(source=str(f),reports=count))
   assert sum(x['reports'] for x in audited)>=58
   (rd/'support-assumptions.json').write_text(json.dumps(audited,indent=2)+'\n')
  gate('all-assumption-outputs',support_audit)
  gate('post-run-identities',pins)
  st.update(rc=0,partial=False,passed=True,kernel_proved=True,verdict='Original Bopt inequivalent; A and Bopt_fixed C-level QCP partial correctness/equivalence checked at VLEN 128/256/512')
 except BaseException as e:
  st['error']=repr(e)
  if isinstance(e,KeyboardInterrupt):st['rc']=130
  print(repr(e),file=sys.stderr,flush=True)
 finally:st['seconds']=time.time()-st['started'];save()
 return st['rc']
if __name__=='__main__':sys.exit(main())
