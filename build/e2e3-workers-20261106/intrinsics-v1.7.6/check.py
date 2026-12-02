#!/usr/bin/env python3
"""v1.7.6 mixed byte-load extension; original contracts and gates stay archived verbatim."""
import argparse,hashlib,importlib.util,json,os,re,resource,shutil,sys,time,traceback
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'v174'))
def module(name,path):
 s=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
base=module('gate174',ROOT/'baseline-v174/check.py');base.ROOT=ROOT
dt=module('diff176',ROOT/'v176/difftest.py')

def coq(g,path,log,extra=None):
 return g.cmd([sys.executable,ROOT/'v174/coqc.py','-Q',g.run/'lib/rvv','VektoRvv','-Q',g.run/'lib/neon','NeonLib']+(extra or [])+[path],log,mem=32,timeout=1200)

def baseline(g):
 manifest=json.loads((ROOT/'baseline-v175/files.json').read_text());changes={'check.py','neon/neon_contracts.h'};counts={}
 for rel,h in manifest.items():
  assert (ROOT/rel).is_file(),rel
  if base.sha(ROOT/rel)!=h:assert rel in changes,'unexpected old file change: '+rel
 assert base.sha(ROOT/'baseline-v175/check.py')==manifest['check.py']
 for p in (ROOT/'baseline-v175').rglob('*.h'):
  rel=p.relative_to(ROOT/'baseline-v175');old=p.read_bytes();new=(ROOT/rel).read_bytes();assert new.startswith(old),rel
  cs=base.old_contracts(old)
  for c in cs:assert new.count(c)>=old.count(c),rel
  counts[str(rel)]=len(cs)
 old=(ROOT/'baseline-v175/neon/neon_contracts.h').read_bytes();c=next(c for c in base.old_contracts(old) if b'void qcpo_vld1_u8(' in c)
 assert c in (ROOT/'neon/neon_contracts.h').read_bytes()
 mut=old.replace(c,c.replace(b'Require',b'Require ',1),1)
 assert not mut.startswith(old) and c not in mut
 (g.run/'baseline-v175-comparison.json').write_text(json.dumps(dict(counts=counts,original_vld1_u8_exact=True,mutation_rejected=True),indent=2)+'\n')
 g.gate('all v1.7.5 headers unchanged as byte prefixes; original vld1_u8 exact; mutation rejected',True)

def pins(g):
 m=json.loads((ROOT/'MANIFEST-v176.json').read_text())
 for rel,h in m['sources'].items():assert base.sha(ROOT/rel)==h,'source pin mismatch: '+rel
 old=json.loads((ROOT/'v174/tool-pins.json').read_text())
 paths={'qcp':base.ENV/'QCP-V2.1.4/linux-binary/symexec','coqc':base.ENV/'coq-8.20.1/bin/coqc','coq-flags':base.ENV/'runtime/coq-flags.json','env-exec':base.ENV/'env-exec.sh','zig':base.TOOLS/'ziglang/zig','gcc':Path(shutil.which('gcc')),'python':Path(sys.executable)}
 for a in ('riscv64','aarch64'):
  paths[a+'-7.2']=base.TOOLS/f'qemu-{a}-static';paths[a+'-11.1.3']=base.TOOLS/f'qemu-11.1.3-dl/x/usr/bin/qemu-{a}'
 for k,p in paths.items():assert base.sha(p)==old[k]['sha256'],k
 expected=json.loads((ROOT/'v176/tool-pins.json').read_text())
 assert base.sha(base.ENV/'QCP-V2.1.4/linux-binary/StrategyCheck')==expected['StrategyCheck']
 g.gate('package sources and inherited compiler/QEMU/Coq plus StrategyCheck pins',True)

def legacy(g):
 snap=g.run/'v175-replay-package';shutil.copytree(ROOT,snap)
 for rel in ['check.py','neon/neon_contracts.h']:shutil.copyfile(ROOT/'baseline-v175'/rel,snap/rel)
 g.cmd([sys.executable,snap/'check.py','--jobs',g.a.jobs,'--run-dir',g.run/'v175-run'],'v175-replay.log',mem=64,timeout=3600)
 s=json.loads((g.run/'v175-run/status.json').read_text());assert s['rc']==0 and s['complete'] and s['jobs']==g.a.jobs
 g.gate('fresh complete v1.7.5 replay, including all three RVV VLENs and both QEMU versions',True)

def prepare_models(g):
 lib=g.run/'lib';prev=g.run/'v175-run/lib'
 if prev.exists():shutil.copytree(prev,lib)
 else:
  for isa in ('rvv','neon'):(lib/isa).mkdir(parents=True,exist_ok=True)
  for f in ['RvvModel.v','DiffLib.v']:
   shutil.copyfile(ROOT/'rvv'/f,lib/'rvv'/f);coq(g,lib/'rvv'/f,f'v176/{f}.log')
  shutil.copyfile(ROOT/'neon/NeonLib.v',lib/'neon/NeonLib.v');coq(g,lib/'neon/NeonLib.v','v176/NeonLib.log')
 for f in ['NeonLibFacts.v','NeonMixedU8.v']:
  shutil.copyfile(ROOT/'neon'/f,lib/'neon'/f);coq(g,lib/'neon'/f,f'v176/{f}.log')


def strategies(g):
 d=g.run/'v176';src=d/'strategies';out=d/'strategy-coq';src.mkdir(parents=True);out.mkdir()
 for p in (ROOT/'neon/strategies').glob('u8_mixed*'):shutil.copyfile(p,src/p.name)
 g.cmd([base.ENV/'env-exec.sh','StrategyCheck','--arch=64','--endian=little','--no-exec-info',f'--input-file={src/"u8_mixed.strategies"}',f'--coq-output-dir={out}','--coq-logic-path=u8_mixed'],'v176/StrategyCheck.log',mem=64,timeout=600)
 shutil.copyfile(ROOT/'neon/strategies/u8_mixed_strategy_proof.v',out/'u8_mixed_strategy_proof.v')
 extra=['-Q',out,'u8_mixed']
 for f in ['u8_mixed_strategy_goal.v','u8_mixed_strategy_proof.v']:coq(g,out/f,f'v176/{f}.log',extra)
 names=['NeonLib.NeonMixedU8.'+n for n in re.findall(r'^(?:Definition|Lemma|Theorem)\s+(\w+)',(ROOT/'neon/NeonMixedU8.v').read_text(),re.M)]
 names += ['u8_mixed.u8_mixed_strategy_proof.u8_mixed_strategy'+str(i)+'_correctness' for i in range(1,5)]
 pa=d/'PA176.v';pa.write_text('Require NeonLib.NeonMixedU8 u8_mixed.u8_mixed_strategy_proof.\n'+''.join('Print Assumptions '+n+'.\n' for n in names))
 text=coq(g,pa,'v176/assumptions.log',extra)
 allow={l.split('#')[0].strip().split()[0] for l in (ROOT/'v174/assumptions-allowlist.txt').read_text().splitlines() if l.split('#')[0].strip()}
 seen=set(re.findall(r'^(\S+)\s*:',text,re.M))-{'Axioms'}
 assert text.count('Closed under the global context')+text.count('Axioms:')==len(names)
 assert not(seen-allow) and 'addr_of_arrow_field_inv' not in text,sorted(seen-allow)
 for f in [ROOT/'neon/NeonMixedU8.v',ROOT/'neon/strategies/u8_mixed_strategy_proof.v']:
  assert not re.search(r'^\s*(Axiom|Parameter|Admitted|Hypothesis)\b',f.read_text(),re.M) and 'admit.' not in f.read_text()
 g.gate('new mixed relation/length/prefix/noninterference/full special case plus four reliable strategies',True,dict(assumptions=sorted(seen),checked=len(names)))
 return src,out

def qcp(g,src,out):
 d=g.run/'v176';regen=d/'generated'
 g.cmd([sys.executable,ROOT/'neon/gen_v176.py',regen],'v176/regenerate.log')
 assert (regen/'neon_contracts.h').read_bytes()==(ROOT/'neon/neon_contracts.h').read_bytes()
 template=(ROOT/'v176/callers.c.in').read_text().replace('@HEADER@',str(ROOT/'neon/neon_contracts.h')).replace('@ALIAS@',str(ROOT/'neon/vld1_u8_mixed_alias.h'))
 for v in (128,256,512):
  p=d/f'qcp{v}';p.mkdir();c=p/'callers.c';c.write_text(template);flat=p/'unit.c'
  g.cmd(['gcc','-E','-P','-CC',c,'-o',flat],f'v176/qcp{v}/cpp.log')
  log=g.cmd([base.ENV/'env-exec.sh','qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info',f'--input-file={flat}',f'--coq-output-dir={p/"coq"}',f'--coq-logic-path=Mixed176V{v}','-slp',src,'u8_mixed'],f'v176/qcp{v}/qcp.log',mem=64,timeout=600)
  assert 'Successfully finished symbolic execution' in log and 'fatal error:' not in log
  for name in ('caller_mixed','caller_old','caller_prefix','caller_full_using_mixed'):assert 'End of function `'+name+'`' in log
  goals=list((p/'coq').glob('*_goal.v'));assert goals
  for goal in goals:coq(g,goal,f'v176/qcp{v}/goal.log',['-Q',out,'u8_mixed'])
 g.gate('three profile caller checks: unchanged full API, direct mixed, alias prefix+undef, full-to-mixed',True)

def difftest(g):
 d=g.run/'v176';cs=dt.cases();inp='\n'.join(dt.encode(c) for c in cs)+'\n';(d/'input.txt').write_text(inp)
 exe=d/'load_u8.elf';g.cmd([base.TOOLS/'ziglang/zig','cc','-target','aarch64-linux-musl','-O2','-static','-ffp-contract=off',ROOT/'v176/load_u8.c','-o',exe],'v176/build.log',timeout=600)
 results=[]
 for mode in ('7.2','11.1.3'):
  qm=base.TOOLS/'qemu-aarch64-static' if mode=='7.2' else base.TOOLS/'qemu-11.1.3-dl/x/usr/bin/qemu-aarch64'
  text=g.cmd([qm,exe],f'v176/qemu-{mode}.out',input=inp,timeout=300);rows=[[int(x) for x in l.split()] for l in text.splitlines()]
  assert len(rows)==len(cs) and all(len(row)==8 for row in rows);results.append(rows)
 assert results[0]==results[1]
 rows=results[0];groups=17*9*12
 for i in range(groups):
  rr=cs[i*4]['r'];assert all(rows[i*4+k][:rr]==rows[i*4][:rr] for k in range(4))
 jobs=[]
 for start in range(0,len(cs),256):
  p=d/f'Diff176_{start//256:02d}.v';p.write_text(dt.coq_file(cs[start:start+256],rows[start:start+256]));jobs.append(p)
 g.pool(lambda p:coq(g,p,f'v176/coq/{p.stem}.log'),jobs)
 # Each rejection uses the model equality, never a parser/type failure.
 checks=[]
 checks.append(('full_bit_flip',jobs[0].read_text().replace(' out &&',' (match out with nil => nil | x::xs => Z.lxor x 1::xs end) &&',1)))
 for name,r,value in [('known_prefix_bit_flip',1,None),('unknown_byte_range',0,256)]:
  i=next(i for i,c in enumerate(cs) if c['r']==r);bad=rows[i][:];bad[0]=(bad[0]^1) if value is None else value
  text=dt.coq_file([cs[i]],[bad]);text=text.replace('leqb (expected_window i m) out &&','true &&')
  checks.append((name,text))
 for name,text in checks:
  p=d/(name+'.v');p.write_text(text)
  try:coq(g,p,f'v176/negative-{name}.log')
  except RuntimeError:assert 'Unable to unify' in (d/f'negative-{name}.log').read_text()
  else:raise RuntimeError('negative control accepted: '+name)
 cov=dict(name='qcpo_vld1_u8_mixed',cases=len(cs),compared_lanes=8*len(cs),known_lengths=list(range(9)),offsets=list(range(17)),padding_variants=4,prefix_groups=groups,qemu_versions=['7.2','11.1.3'],integration_profiles=[128,256,512],all_backing_bytes_initialized=True,bit_exact=True,mixed_relation=True,negative_controls=[n for n,_ in checks])
 (g.run/'coverage-v176.json').write_text(json.dumps(cov,indent=2)+'\n')
 g.gate('two QEMU versions bit-exact against full model and mixed relation; padding invariance and negatives',True,cov)

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',required=True);ap.add_argument('--stage',choices=['additive']);a=ap.parse_args()
 g=base.Gate(a);g.status.update(version='1.7.6',package_manifest_sha256=base.sha(ROOT/'MANIFEST-v176.json'))
 try:
  pins(g);baseline(g)
  if not a.stage:legacy(g)
  prepare_models(g);src,out=strategies(g);qcp(g,src,out);difftest(g)
  g.status.update(rc=3 if a.stage else 0,complete=not bool(a.stage))
 except Exception as e:
  traceback.print_exc();g.status.update(rc=1,error=str(e))
 finally:
  g.status['wall_seconds']=time.monotonic()-g.t0;r=resource.getrusage(resource.RUSAGE_CHILDREN);g.status['resource_children']=dict(user_seconds=r.ru_utime,system_seconds=r.ru_stime,maxrss_kib=r.ru_maxrss);g.save()
 return g.status['rc']
if __name__=='__main__':sys.exit(main())
