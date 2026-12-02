#!/usr/bin/env python3
"""v1.7.5: immutable v1.7.4 replay plus the new NEON provider.
Only a full fresh run may return zero; --stage additive is explicitly partial.
"""
import argparse,hashlib,importlib.util,json,random,re,resource,shutil,sys,time,traceback
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'v174'))
spec=importlib.util.spec_from_file_location('gate174',ROOT/'baseline-v174/check.py')
base=importlib.util.module_from_spec(spec);spec.loader.exec_module(base);base.ROOT=ROOT

def baseline(g):
 expected=json.loads((ROOT/'baseline-v174/files.json').read_text());counts={}
 changes={'check.py','neon/neon_contracts.h','neon/NeonLib.v'}
 for rel,h in expected.items():
  p=ROOT/rel;assert p.is_file(),rel
  if base.sha(p)!=h:assert rel in changes,'unexpected old file change: '+rel
 for rel in ['check.py','neon/NeonLib.v','neon/neon_contracts.h']:
  assert base.sha(ROOT/'baseline-v174'/rel)==expected[rel],rel
 for p in (ROOT/'baseline-v174').rglob('*.h'):
  rel=p.relative_to(ROOT/'baseline-v174');old=p.read_bytes();new=(ROOT/rel).read_bytes()
  assert new.startswith(old),str(rel)
  contracts=base.old_contracts(old)
  for c in contracts:assert new.count(c)>=old.count(c),str(rel)
  counts[str(rel)]=len(contracts)
 old=(ROOT/'baseline-v174/neon/NeonLib.v').read_bytes();assert (ROOT/'neon/NeonLib.v').read_bytes().startswith(old)
 sample=(ROOT/'baseline-v174/neon/neon_contracts.h').read_bytes();contract=base.old_contracts(sample)[0]
 mutation=sample.replace(contract,contract.replace(b'Require',b'Require ',1),1)
 assert not mutation.startswith(sample) and any(c not in mutation for c in base.old_contracts(sample))
 (g.run/'baseline-v174-comparison.json').write_text(json.dumps(dict(counts=counts,mutation_rejected=True,changed=sorted(changes)),indent=2)+'\n')
 g.gate('all v1.7.4 contracts byte-identical, models append-only, mutation rejected',True,dict(headers=len(counts),contracts=sum(counts.values())))

def legacy(g):
 snapshot=g.run/'v174-replay-package'
 shutil.copytree(ROOT,snapshot)
 for rel in ['check.py','neon/NeonLib.v','neon/neon_contracts.h']:
  shutil.copyfile(ROOT/'baseline-v174'/rel,snapshot/rel)
 # The legacy gate validates its own original v174 manifest and every old test in a fresh directory.
 g.cmd([sys.executable,snapshot/'check.py','--jobs',g.a.jobs,'--run-dir',g.run/'v174-run'],'v174-replay.log',mem=64,timeout=1800)
 s=json.loads((g.run/'v174-run/status.json').read_text())
 assert s['rc']==0 and s['complete'] and s['jobs']==g.a.jobs
 g.gate('fresh v1.7.4 full replay: RVV VLEN128/256/512, both QEMU versions, negative controls',True,dict(status='v174-run/status.json',manifest=s['package_manifest_sha256']))

def additive(g):
 d=g.run/'v175';d.mkdir();lib=g.run/'lib'
 if (g.run/'v174-run/lib').exists():
  shutil.copytree(g.run/'v174-run/lib',lib)
 else:
  for isa in ('rvv','neon'):(lib/isa).mkdir(parents=True,exist_ok=True)
  for f in ['RvvModel.v','DiffLib.v']:
   shutil.copyfile(ROOT/'rvv'/f,lib/'rvv'/f);g.coq(lib/'rvv'/f)
 shutil.copyfile(ROOT/'neon/NeonLib.v',lib/'neon/NeonLib.v');g.coq(lib/'neon/NeonLib.v','v175/model.log')
 shutil.copyfile(ROOT/'neon/NeonV175Facts.v',lib/'neon/NeonV175Facts.v');g.coq(lib/'neon/NeonV175Facts.v','v175/facts.log')
 pa=d/'PA175.v';pa.write_text('Require NeonLib.NeonLib NeonLib.NeonV175Facts.\n'+''.join('Print Assumptions '+n+'.\n' for n in [
  'NeonLib.NeonLib.n_vreinterpretq_u16_s16',
  'NeonLib.NeonV175Facts.len_vreinterpretq_u16_s16',
  'NeonLib.NeonV175Facts.reinterpretq_u16_s16_same_bits_model']))
 out=g.coq(pa,'v175/assumptions.log');assert out.count('Closed under the global context')==3 and 'Axioms:' not in out
 g.gate('new model, length/bit-view lemmas compile; Print Assumptions closed',True)
 generated=d/'generated'
 g.cmd([sys.executable,ROOT/'neon/gen_v175.py',generated],'v175/regenerate.log')
 assert (generated/'neon_contracts.h').read_bytes()==(ROOT/'neon/neon_contracts.h').read_bytes()
 g.gate('new contract regenerates byte-identically',True)
 # A same-shape forwarding caller checks resource ghost binding and out-parameter ABI.
 src=d/'caller.c';src.write_text(f'''#include "{ROOT/'neon/neon_contracts.h'}"
void w_reinterpret(uint16x8_t *r, const int16x8_t *a)
/*@ With (X : list Z)
    Require UShortArray::full(a->s, 8, X) * UShortArray::undef_full(r->s, 8)
    Ensure UShortArray::full(a@pre->s, 8, X) * UShortArray::full(r@pre->s, 8, n_vreinterpretq_u16_s16(X)) */
{{ qcpo_vreinterpretq_u16_s16(r,a) /*@ where X0 = X */; }}
''')
 for v in (128,256,512):
  q=d/f'qcp{v}';q.mkdir();unit=q/'unit.c'
  g.cmd(['gcc','-E','-P','-CC',src,'-o',unit],f'v175/qcp{v}/cpp.log')
  out=g.cmd([base.ENV/'env-exec.sh','qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info',f'--input-file={unit}',f'--coq-output-dir={q/"proof"}',f'--coq-logic-path=New175V{v}'],f'v175/qcp{v}/qcp.log',mem=64,timeout=600)
  assert 'End of function `w_reinterpret`' in out and 'Successfully finished symbolic execution' in out
  goals=list((q/'proof').glob('*_goal.v'));assert goals
  for p in goals:g.coq(p,f'v175/qcp{v}/goal.log')
 g.gate('new NEON contract/caller parsed and goal types compiled for all three integration profiles',True)
 # Fixed-width AArch64 intrinsic: all 65536 possible lane patterns, plus cross-lane/random patterns.
 cases=[[i+j for j in range(8)] for i in range(0,65536,8)]
 edges=[0,1,0x7fff,0x8000,0xffff,0x5555,0xaaaa,0xff00]
 cases += [edges[k:]+edges[:k] for k in range(8)]
 rng=random.Random(175);cases += [[rng.randrange(65536) for _ in range(8)] for _ in range(128)]
 inp='\n'.join(' '.join(map(str,c)) for c in cases)+'\n';(d/'input.txt').write_text(inp)
 exe=d/'reinterpret.elf'
 g.cmd([base.TOOLS/'ziglang/zig','cc','-target','aarch64-linux-musl','-O2','-static','-ffp-contract=off',ROOT/'v175/reinterpret.c','-o',exe],'v175/build.log',timeout=600)
 rows=[]
 for mode in ('7.2','11.1.3'):
  qm=base.TOOLS/'qemu-aarch64-static' if mode=='7.2' else base.TOOLS/'qemu-11.1.3-dl/x/usr/bin/qemu-aarch64'
  txt=g.cmd([qm,exe],f'v175/qemu-{mode}.out',input=inp,timeout=300)
  data=[[int(x) for x in line.split()] for line in txt.splitlines()]
  assert len(data)==len(cases) and all(len(a)==8 for a in data)
  rows.append(data)
 assert rows[0]==rows[1]
 meta=[dict(vl=0,regs=[c],scalars=[]) for c in cases]
 # Split only the finite test data; every input still goes through the same named model.
 jobs=[]
 for offset in range(0,len(cases),256):
  p=d/f'Reinterpret175_{offset//256:02d}.v'
  p.write_text(base.dt.coq_data('vreinterpretq_u16_s16',meta[offset:offset+256],rows[0][offset:offset+256],'n_vreinterpretq_u16_s16 (nth 0 r nil)','neon'))
  jobs.append(p)
 g.pool(lambda p:g.coq(p,f'v175/coq/{p.stem}.log'),jobs)
 p=jobs[0]
 bad=d/'Negative175.v';bad.write_text(p.read_text().replace(') out.',') (match out with nil => nil | x :: xs => Z.lxor x 1 :: xs end).',1))
 try:g.coq(bad,'v175/negative.log')
 except RuntimeError:assert 'Unable to unify' in (d/'negative.log').read_text()
 else:raise RuntimeError('negative control unexpectedly accepted')
 coverage=dict(name='qcpo_vreinterpretq_u16_s16',cases=len(cases),compared_lanes=8*len(cases),exhaustive_lane_patterns=65536,qemu_versions=['7.2','11.1.3'],qcp_profiles=[128,256,512],result='bit-exact-pass',negative_rejected=True)
 (g.run/'coverage-v175.json').write_text(json.dumps(coverage,indent=2)+'\n')
 g.gate('new intrinsic matches Coq bit-for-bit on both QEMU versions; negative rejected',True,coverage)

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',required=True);ap.add_argument('--stage',choices=['additive']);a=ap.parse_args()
 g=base.Gate(a);g.status['package_manifest_sha256']=base.sha(ROOT/'MANIFEST-v175.json');g.status['version']='1.7.5'
 try:
  manifest=json.loads((ROOT/'MANIFEST-v175.json').read_text())
  for rel,h in manifest['sources'].items():assert base.sha(ROOT/rel)==h,'source pin mismatch: '+rel
  # Pinned tool identities are inherited literally from v1.7.4.
  baseline(g)
  if not a.stage:legacy(g)
  additive(g)
  g.status.update(rc=3 if a.stage else 0,complete=not bool(a.stage))
 except Exception as e:
  traceback.print_exc();g.status.update(rc=1,error=str(e))
 finally:
  g.status['wall_seconds']=time.monotonic()-g.t0
  ru=resource.getrusage(resource.RUSAGE_CHILDREN);g.status['resource_children']=dict(user_seconds=ru.ru_utime,system_seconds=ru.ru_stime,maxrss_kib=ru.ru_maxrss);g.save()
 return g.status['rc']
if __name__=='__main__':sys.exit(main())
