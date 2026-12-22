#!/usr/bin/env python3
"""v1.7.4 additive-library gate. Historical gates are retained as historical artifacts.
All new providers are freshly regenerated, parsed, and bit-compared with the Coq model.
"""
import argparse,concurrent.futures,hashlib,json,os,re,resource,shutil,subprocess,sys,threading,time,traceback
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'v174'))
import difftest as dt
ENV=Path(os.environ.get('VEKTO_QCP_HOME','/srv/home/yuechunsun/tools/lean/.local/qcp'))
TOOLS=Path(os.environ.get('VEKTO_ISA_TOOLS','/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools'))
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
class Gate:
 def __init__(self,a):
  self.a=a;self.run=Path(a.run_dir).resolve();self.run.mkdir(parents=True,exist_ok=True)
  if any(self.run.iterdir()):raise ValueError('run-dir must be empty')
  self.lock=threading.Lock();self.status=dict(argv=[sys.executable]+sys.argv,command_line=__import__('shlex').join([sys.executable]+sys.argv),jobs=a.jobs,started=time.time(),commands=[],gates=[],complete=False,rc=None)
  self.status['package_manifest_sha256']=sha(ROOT/'MANIFEST-v174.json') if (ROOT/'MANIFEST-v174.json').exists() else None
  self.t0=time.monotonic()
 def save(self):
  with self.lock:(self.run/'status.json').write_text(json.dumps(self.status,indent=2)+'\n')
 def gate(self,name,ok,details=None):
  self.status['gates'].append(dict(name=name,ok=bool(ok),details=details));self.save();print(('PASS ' if ok else 'FAIL ')+name,flush=True)
  if not ok:raise RuntimeError(name)
 def cmd(self,args,log,mem=32,timeout=900,cwd=None,input=None):
  args=list(map(str,args));wrapper=[sys.executable,str(ROOT/'v174/limit_exec.py'),str(mem)]+args
  start=time.time();p=self.run/log;p.parent.mkdir(parents=True,exist_ok=True)
  rc=None
  try:
   with p.open('w') as f:
    env=dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(self.run/'zig-global-cache'), ZIG_LOCAL_CACHE_DIR=str(self.run/'zig-local-cache'))
    r=subprocess.run(wrapper,input=input,text=True,stdout=f,stderr=subprocess.STDOUT,cwd=cwd,timeout=timeout,env=env)
   rc=r.returncode
  except subprocess.TimeoutExpired:rc=124
  finally:
   with self.lock:self.status['commands'].append(dict(argv=wrapper,command_line=__import__('shlex').join(wrapper),cwd=str(cwd or Path.cwd()),timeout_seconds=timeout,memory_gib=mem,start=start,wall_seconds=time.time()-start,rc=rc,log=log))
  if rc!=0:raise RuntimeError(f'{log}: rc={rc}; see {p}')
  return p.read_text()
 def coq(self,p,log=None):
  lib=self.run/'lib'
  return self.cmd([sys.executable,ROOT/'v174/coqc.py','-Q',lib/'rvv','VektoRvv','-Q',lib/'neon','NeonLib',p],log or ('coq/'+p.stem+'.log'),timeout=1200)
 def pool(self,fn,items):
  with concurrent.futures.ThreadPoolExecutor(max_workers=self.a.jobs) as ex:
   results=list(ex.map(fn,items))
  return results

def pins(g):
 manifest=json.loads((ROOT/'MANIFEST-v174.json').read_text())
 for rel,h in manifest['sources'].items():assert sha(ROOT/rel)==h, 'source pin mismatch: '+rel
 expected=json.loads((ROOT/'v174/tool-pins.json').read_text())
 paths={'qcp':ENV/'QCP-V2.1.4/linux-binary/symexec','coqc':ENV/'coq-8.20.1/bin/coqc','coq-flags':ENV/'runtime/coq-flags.json','env-exec':ENV/'env-exec.sh','zig':TOOLS/'ziglang/zig','gcc':Path(shutil.which('gcc')),'python':Path(sys.executable)}
 for arch in ('riscv64','aarch64'):
  paths[arch+'-7.2']=TOOLS/f'qemu-{arch}-static'
  paths[arch+'-11.1.3']=TOOLS/f'qemu-11.1.3-dl/x/usr/bin/qemu-{arch}'
 for k,p in paths.items():assert sha(p)==expected[k]['sha256'], 'tool pin mismatch: '+k
 for rel,h in expected['vendor'].items():assert sha(ROOT/'v174/tools-vendor'/rel)==h,rel
 g.gate('pinned QCP/Coq/Zig/QEMU binaries and vendored lowering tool',True,{k:str(p) for k,p in paths.items()})

def old_contracts(data):
 # Full declaration plus adjacent specification bytes, no whitespace normalisation.
 return re.findall(rb'(?:void|int|unsigned int|unsigned char|signed char|float|size_t|long long|unsigned long long)\s+\w+\([^;{}]*?\)\s*/\*@.*?\*/;',data,re.S)
def baseline(g):
 manifest=json.loads((ROOT/'baseline-v173/files.json').read_text());counts={};changed=[]
 for rel,h in manifest.items():
  p=ROOT/rel
  if not p.is_file():raise RuntimeError('missing baseline file '+rel)
  if sha(p)!=h:
   allowed=rel in ('rvv/RvvModel.v','neon/NeonLib.v','neon/neon_contracts.h') or re.fullmatch(r'rvv/rvv_contracts_vlen(128|256|512).h',rel)
   g.gate('allowed additive file '+rel,allowed)
   changed.append(rel)
 for p in (ROOT/'baseline-v173').rglob('*.h'):
  rel=p.relative_to(ROOT/'baseline-v173');old=p.read_bytes();new=(ROOT/rel).read_bytes()
  assert new.startswith(old),str(rel)
  cs=old_contracts(old)
  for c in cs:assert new.count(c)>=old.count(c),(str(rel),c[:90])
  counts[str(rel)]=len(cs)
 # Mutation control tests the same byte comparator, including whitespace and Require/Ensure changes.
 sample=next(p for p in (ROOT/'baseline-v173/rvv').glob('rvv_contracts_vlen128.h'))
 old=sample.read_bytes();c=old_contracts(old)[0];mut=old.replace(c,c.replace(b'Require',b'Require ',1),1)
 assert not mut.startswith(old) and any(t not in mut for t in old_contracts(old))
 # Check old model prefixes against independently recorded pre-copy hashes.
 for rel,marker in [('rvv/RvvModel.v',b'\n(* v1.7.4 additions.'),('neon/NeonLib.v',b'\n(* v1.7.4:')]:
  data=(ROOT/rel).read_bytes();base=data[:data.index(marker)]
  assert hashlib.sha256(base).hexdigest()==manifest[rel],rel
 (g.run/'baseline-comparison.json').write_text(json.dumps(dict(counts=counts,changed=changed,mutation_rejected=True),indent=2)+'\n')
 g.gate('v173 contracts byte-identical; all other baseline files exact; mutation rejected',True,dict(headers=len(counts),contracts=sum(counts.values())))

def inventory(g):
 old=json.loads((ROOT/'rvv/rvv_ops.json').read_text())['ops']
 assert not (set(old)&set(dt.OPS)), 'new table shadows old provider'
 evidence={}
 for v in (128,256,512):
  text=(ROOT/f'rvv/rvv_contracts_vlen{v}.h').read_text()
  for n in dt.OPS:assert len(re.findall(r'\b'+re.escape(n)+r'\s*\(',text))==1,n
 for n in dt.NEON:assert 'qcpo_'+n+'(' in (ROOT/'neon/neon_contracts.h').read_text()
 headers='\n'.join((ROOT/p).read_text() for p in ['rvv/rvv_contracts_vlen128.h','neon/neon_contracts.h'])
 for p in (ROOT/'v174/requests').glob('*/REQUEST-INTRINSIC.md'):
  need=set(re.findall(r'__riscv_[A-Za-z0-9_]+',p.read_text()))
  missing=[]
  for n in need:
   name=n if n.startswith('__riscv_vsetvl') else 'qcp_p_'+n.removeprefix('__riscv_')
   if name+'(' not in headers:missing.append(name)
  assert not missing,(p.parent.name,missing)
  evidence[p.parent.name]=dict(explicit_rvv_names=sorted(need),missing=missing)
 (g.run/'request-coverage.json').write_text(json.dumps(evidence,indent=2)+'\n')
 g.gate('new tables do not shadow old providers; all explicit requested RVV names present',True,evidence)

def regenerate(g):
 out=g.run/'regenerated';out.mkdir()
 for isa in ('rvv','neon'):
  d=out/isa
  g.cmd([sys.executable,ROOT/isa/'gen_v174.py',d],f'regen-{isa}.log')
  for p in d.glob('*.h'):assert p.read_bytes()==(ROOT/isa/p.name).read_bytes(),p.name
 g.gate('deterministic table-generated additions',True)

def models(g):
 lib=g.run/'lib'
 for isa,files in [('rvv',['RvvModel.v','DiffLib.v','RvvNan.v','RvvArray.v']),('neon',['NeonLib.v'])]:
  (lib/isa).mkdir(parents=True)
  for f in files:shutil.copyfile(ROOT/isa/f,lib/isa/f)
 g.pool(lambda p:g.coq(p),[lib/'rvv/RvvModel.v',lib/'neon/NeonLib.v'])
 g.pool(lambda p:g.coq(p),[lib/'rvv'/f for f in ('DiffLib.v','RvvNan.v','RvvArray.v')])
 facts=lib/'neon/NeonV174Facts.v'
 shutil.copyfile(ROOT/'neon/NeonV174Facts.v',facts);g.coq(facts)
 g.gate('fresh Coq models, shared array lemmas, and all new list lengths compile',True)
 # Print every new definition and lemma (not merely one summary theorem).
 names=[]
 for p,prefix in [(lib/'rvv/RvvModel.v','VektoRvv.RvvModel.'),(lib/'neon/NeonLib.v','NeonLib.NeonLib.'),(facts,'NeonLib.NeonV174Facts.')]:
  txt=p.read_text();txt=txt[txt.find('(* v1.7.4'): ] if p!=facts else txt
  assert not re.search(r'\b(?:Axiom|Parameter|Admitted|admit)\b',txt)
  names += [prefix+n for n in re.findall(r'^(?:Definition|Lemma|Theorem)\s+(\w+)',txt,re.M)]
 pa=g.run/'PA.v';pa.write_text('Require VektoRvv.RvvModel NeonLib.NeonLib NeonLib.NeonV174Facts.\n'+''.join(f'Print Assumptions {n}.\n' for n in names))
 out=g.coq(pa)
 seen=set(re.findall(r'^(\S+)\s*:',out,re.M))-{'Axioms'}
 allowed={l.split('#')[0].strip().split()[0] for l in (ROOT/'v174/assumptions-allowlist.txt').read_text().splitlines() if l.split('#')[0].strip()}
 g.gate('Print Assumptions: every new definition/lemma within allowlist',not (seen-allowed) and out.count('Closed under the global context')+out.count('Axioms:')==len(names),dict(names=len(names),seen=sorted(seen),outside=sorted(seen-allowed)))

def qcp(g):
 def one(item):
  isa,v=item;d=g.run/f'qcp-{isa}{v}';d.mkdir()
  hdr=ROOT/isa/(f'rvv_contracts_vlen{v}.h' if isa=='rvv' else 'neon_contracts.h')
  src=d/'triv.c';src.write_text(f'#include "{hdr}"\n'+(f'#include "{ROOT/isa/f"rvv_avl0_contracts_vlen{v}.h"}"\n' if isa=='rvv' else '')+'void triv(void)\n/*@ Require emp Ensure emp */\n{}\n')
  # Exercise each new declaration in a caller with exactly its own pre/post shape.
  text=hdr.read_text();addition=text[text.index('/* v1.7.4'):]
  witnesses=[]
  for contract in old_contracts(addition.encode()):
   c=contract.decode();signature=c[:c.index('/*@')].strip()
   ret,name,ps=dt.parse(signature)
   ann=c[c.index('/*@'):c.index('*/;')+2]
   withtext=ann.split('Require')[0]
   ghosts=re.findall(r'\((\w+)\s*:',withtext)
   where=(' /*@ where '+', '.join(x+' = '+x for x in ghosts)+' */') if ghosts else ''
   call=name+'('+', '.join(p['name'] for p in ps)+')'+where+';'
   witnesses.append(signature.replace(name+'(', 'w_'+name+'(',1)+'\n'+ann+'\n{ '+('return ' if ret!='void' else '')+call+' }\n')
  with src.open('a') as f:
   f.write('\n'.join(witnesses))
   if isa=='rvv':
    f.write(f"size_t w_avl0(size_t avl)\n/*@ With (vf : Z -> Z) Require 0 <= avl && vsl0_ok({v//4}, vf) && emp Ensure __return == vsl_app(vf, avl@pre) && vsl0_ok({v//4}, vf) && emp */\n{{ return __riscv_vsetvl_e8m2(avl) /*@ where(avl0) vf = vf */; }}\n")
  pre=d/'unit.c'
  g.cmd(['gcc','-E','-P','-CC',src,'-o',pre],f'{d.name}/cpp.log')
  out=g.cmd([ENV/'env-exec.sh','qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info',f'--input-file={pre}',f'--coq-output-dir={d/"proof"}',f'--coq-logic-path=Parse{isa}{v}'],f'{d.name}/qcp.log',mem=64,timeout=600)
  assert 'Successfully finished symbolic execution' in out
  for witness in witnesses:
   assert 'End of function `'+re.search(r'w_(\w+)\(',witness)[0][:-1]+'`' in out
  if isa=='rvv':assert 'End of function `w_avl0`' in out
  # Compiles the generated goal too, checking Extern Coq signatures against the live models.
  goals=list((d/'proof').glob('*_goal.v'))
  assert goals
  for p in goals:g.coq(p,f'{d.name}/goal.log')
 g.pool(one,[('rvv',v) for v in (128,256,512)]+[('neon',0)])
 g.gate('QCP parses all new contracts and generated goal Coq types at all VLENs',True)

def native(g):
 d=g.run/'native';d.mkdir();shutil.copyfile(ROOT/'v174/copy_helpers.h',d/'copy_helpers.h')
 # Re-run the pinned rule tool and compare generated helper header.
 genout=d/'copy-gen'
 # Resolve external tool paths explicitly. The movable package does not need an enclosing repository or XNNPACK headers.
 config=json.loads((ROOT/'v174/tools-vendor/rvv_ptr_lower/config.json').read_text())
 config.update(clang=[str(TOOLS/'ziglang/zig'),'clang'],clang_resource_include=str(TOOLS/'ziglang/lib/include'),
               libc_includes=[str(TOOLS/'ziglang/lib/libc/include'/p) for p in ('riscv64-linux-musl','generic-musl','any-linux-any')],
               user_includes=[],profiles={'xnn':['stdint.h','stddef.h','riscv_vector.h']})
 config['isa']['rvv'].update({k:config[k] for k in ('clang','clang_resource_include','libc_includes','user_includes','profiles')})
 # Override paths only in the generated runtime configuration; the vendored rules/template remain byte-identical.
 cfg=d/'tool-config.json';cfg.write_text(json.dumps(config,indent=2)+'\n')
 g.cmd([sys.executable,ROOT/'v174/tools-vendor/rvv_ptr_lower/rvv_ptr_lower.py',ROOT/'v174/copy_probe.c','--config',cfg,'--out-dir',genout], 'native/copy-gen.log',timeout=300)
 assert (genout/'qcp_rvv_ptr_ops.h').read_bytes()==(d/'copy_helpers.h').read_bytes()
 g.gate('copy tests include and execute exact pinned-tool generated bodies',True)
 zig=TOOLS/'ziglang/zig'
 def build(item):
  isa,v=item;p=d/f'{isa}{v}.c';p.write_text(dt.rv_native(v) if isa=='rvv' else dt.neon_native());exe=p.with_suffix('.elf')
  cmd=[zig,'cc','-target','riscv64-linux-musl' if isa=='rvv' else 'aarch64-linux-musl','-O2','-static','-ffp-contract=off']
  if isa=='rvv':cmd+=['-mcpu=baseline+v']
  g.cmd(cmd+[p,'-o',exe],f'native/build-{isa}{v}.log',timeout=600)
  return isa,v,exe
 built=g.pool(build,[('rvv',v) for v in (128,256,512)]+[('neon',0)])
 coqjobs=[];coverage=[]
 for isa,v,exe in built:
  cases=dt.rv_cases(v) if isa=='rvv' else dt.neon_cases()
  flat=[c for cs in cases.values() for c in cs];inp='\n'.join(dt.encode(c) for c in flat)+'\n';(d/f'{isa}{v}.in').write_text(inp)
  modes=['7.2','11.1.3','11.1.3-ones'] if isa=='rvv' else ['7.2','11.1.3']
  outputs=[]
  for mode in modes:
   qm=(TOOLS/f'qemu-{"riscv64" if isa=="rvv" else "aarch64"}-static') if mode=='7.2' else TOOLS/f'qemu-11.1.3-dl/x/usr/bin/qemu-{"riscv64" if isa=="rvv" else "aarch64"}'
   cmd=[qm]
   if isa=='rvv':cmd+=['-cpu',f'rv64,v=true,vlen={v},elen=64,vext_spec=v1.0'+(',rvv_ta_all_1s=true,rvv_ma_all_1s=true' if mode.endswith('ones') else '')]
   txt=g.cmd(cmd+[exe],f'native/{isa}{v}-{mode}.out',input=inp,timeout=300)
   rows=[[int(x) for x in l.split()] for l in txt.splitlines()]
   assert len(rows)==len(flat),(isa,v,mode,len(rows),len(flat))
   for c,row in zip(flat,rows):assert len(row)==c['nout']
   outputs.append(rows)
  assert all(rows==outputs[0] for rows in outputs[1:]),'cross-emulator output mismatch'
  offset=0
  for idx,(n,cs) in enumerate(cases.items()):
   rows=outputs[0][offset:offset+len(cs)];offset+=len(cs)
   if isa=='rvv':expr=dt.coq_expr(n,dt.OPS[n],v)
   else:
    e=dt.NEON[n];expr='n_'+n+' '+' '.join(f'(nth {i} r nil)' for i in range(len(e['src'])))
    if 'dest' not in e:expr=f'[NeonLib.w32 ({expr})]'
   p=d/f'Dt_{isa}{v}_{idx}.v';p.write_text(dt.coq_data(n,cs,rows,expr,isa));coqjobs.append(p)
   coverage.append(dict(isa=isa,vlen=v,name=n,cases=len(cs),compared_lanes=sum(c['nout'] for c in cs),modes=modes,coq=p.name))
  g.gate(f'{isa}{v}: two QEMU versions agree bit-for-bit',True,dict(cases=len(flat)))
 # Compile each operation file; new model is the only numeric oracle.
 g.pool(lambda p:g.coq(p),coqjobs)
 g.gate('all real-intrinsic outputs equal named Coq models bit-for-bit',True)
 # Negative control per operation/VLEN: flip an observed bit; it MUST fail at the final model equality.
 def neg(p):
  txt=p.read_text();bad=p.with_name('Neg_'+p.stem+'.v')
  # Flip the low bit of each nonempty observed result. Empty active prefixes stay empty.
  txt=txt.replace(') out.', ') (match out with nil => nil | x :: xs => Z.lxor x 1 :: xs end).',1)
  bad.write_text(txt)
  try:g.coq(bad,'negative/'+p.stem+'.log')
  except RuntimeError:
   log=(g.run/'negative'/f'{p.stem}.log').read_text();assert 'Unable to unify' in log or 'Cannot find a relation' in log or 'Not convertible' in log,log[-400:];return
  raise RuntimeError('negative control unexpectedly passed '+p.name)
 g.pool(neg,coqjobs)
 (g.run/'coverage.json').write_text(json.dumps(coverage,indent=2)+'\n')
 g.gate('per-operation negative model comparisons rejected',True,dict(groups=len(coqjobs)))

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',required=True);ap.add_argument('--stage',choices=['baseline','models','qcp','native']);a=ap.parse_args();g=Gate(a)
 try:
  pins(g);baseline(g);inventory(g);regenerate(g)
  if a.stage!='baseline':models(g)
  if a.stage not in ('baseline','models'):qcp(g)
  if a.stage is None or a.stage=='native':
   native(g)
   import edges
   edges.run(g,ROOT,TOOLS)
  if a.stage:g.status['rc']=3;g.status['partial']=a.stage
  else:g.status['rc']=0;g.status['complete']=True
 except Exception as e:
  traceback.print_exc();g.status['rc']=1;g.status['error']=str(e)
 finally:
  g.status['wall_seconds']=time.monotonic()-g.t0;g.status['resource_children']=dict(zip(('user_seconds','system_seconds','maxrss_kib'),resource.getrusage(resource.RUSAGE_CHILDREN)[:3]));g.save()
 return g.status['rc']
if __name__=='__main__':sys.exit(main())
