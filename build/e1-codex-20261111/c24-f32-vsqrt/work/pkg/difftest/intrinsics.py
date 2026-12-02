#!/usr/bin/env python3
"""Fresh hardware/model checks for exactly the original kernels' 24 intrinsics."""
import ast
from concurrent.futures import ThreadPoolExecutor
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

PKG=Path(__file__).resolve().parents[1]
ROOT=Path(os.environ['VEKTO_REPO_ROOT']).resolve()
LIB=PKG/'deps/intrinsics-v1.7.4'
TOOLS=ROOT/'research/sol-pipeline-comparison-20261030/tools'
NGEN=PKG/'difftest/generators/neon'
INV=PKG/'difftest/generators/rvv-inventory.json'
OUT,PROOF=map(lambda s:Path(s).resolve(),sys.argv[1:3])
OUT.mkdir(parents=True,exist_ok=False)
start=time.monotonic()
JOBS=int(os.environ.get('VEKTO_JOBS','8'))
status=dict(jobs=JOBS,commands=[],passed=False,partial=True,rc=1)
flags=json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(OUT/'zig-cache'),ZIG_LOCAL_CACHE_DIR=str(OUT/'zig-local'))
def run(label,argv,seconds=900,expected=0,stdin=None):
 cmd=['timeout',str(seconds),'prlimit','--as=34359738368','--',*map(str,argv)]
 p=subprocess.run(cmd,input=stdin,capture_output=True,text=True,env=env)
 (OUT/(label+'.out')).write_text(p.stdout);(OUT/(label+'.err')).write_text(p.stderr)
 status['commands'].append(dict(label=label,argv=cmd,rc=p.returncode,seconds_limit=seconds,memory_bytes=34359738368))
 if expected is not None:assert p.returncode==expected,(label,p.returncode,p.stderr[-300:])
 return p
def run_qemu(label,argv,stdin=None):
 # The shared RVV driver allows five emulator attempts. Retain every attempt;
 # retry only signal 11, never a value mismatch, assertion failure or Coq failure.
 for attempt in range(1,6):
  name=label+'-attempt'+str(attempt)
  result=run(name,argv,expected=None,stdin=stdin)
  if result.returncode==0:
   # Canonical observations always come from a completed attempt. Individual
   # attempt logs, including every failed attempt, remain untouched.
   (OUT/(label+'.out')).write_text(result.stdout)
   (OUT/(label+'.err')).write_text(result.stderr)
   return result
  if result.returncode!=-11:raise RuntimeError((label,'emulator failed',result.returncode))
 raise RuntimeError((label,'five signal-11 emulator exits'))
base=['-Q',OUT/'coq','C19IntrinsicCheck','-Q',PROOF/'coq/NeonLib','NeonLib','-Q',PROOF/'coq/VektoRvv','VektoRvv']
def coq(label,file,expected=0):
 return run(label,[ROOT/'.local/qcp/env-exec.sh',*flags,*base,file],seconds=1800,expected=expected)
def load(name,path):
 spec=importlib.util.spec_from_file_location(name,path);mod=importlib.util.module_from_spec(spec)
 sys.modules[name]=mod;spec.loader.exec_module(mod);return mod
try:
 # Source-call inventory is derived directly from the frozen original text.
 import re
 a=set(re.findall(r'\b(v\w+)\s*\(', (PKG/'impl/f32-vsqrt.A-neon.c').read_text()))
 b=set(re.findall(r'\b(__riscv_\w+)\s*\(', (PKG/'impl/f32-vsqrt.Bopt-rvv.c').read_text()))
 bn={n if n.startswith('__riscv_vsetvl') else n.replace('__riscv_','qcp_p_',1) for n in b}
 assert len(a)==7 and len(bn)==4
 bn.remove('qcp_p_vfsqrt_v_f32m8')
 bn.add('qcp_p_copy_vfloat32m8_t')
 status['coverage']={'neon':sorted(a),'rvv':sorted(bn)}
 # The published NEON hardware harness is executed verbatim, one selected operation at a time.
 for opt in ['O0','O2']:
  run('build-neon-'+opt,[TOOLS/'ziglang/zig','cc','-target','aarch64-linux-musl','-'+opt,
   '-static','-ffp-contract=off','-fno-fast-math',LIB/'neon/difftest/neon_dt.c','-o',OUT/('neon-'+opt)])
 jobs=[(op,opt,ver,q) for op in sorted(a) for opt in ['O0','O2'] for ver,q in [('72',TOOLS/'qemu-aarch64-static'),('11',TOOLS/'qemu-11.1.3-dl/x/usr/bin/qemu-aarch64')]]
 with ThreadPoolExecutor(max_workers=JOBS) as pool:
  list(pool.map(lambda t:run_qemu('neon-'+t[0]+'-'+t[1]+'-'+t[2],[t[3],OUT/('neon-'+t[1]),64,t[0]]),jobs))
 sys.path.insert(0,str(NGEN))
 # Import only definitions: the published generator has an unconditional CLI entry point.
 src=NGEN/'gen_chk.py';tree=ast.parse(src.read_text(),filename=str(src))
 tree.body=[node for node in tree.body if not (isinstance(node,ast.Expr) and isinstance(node.value,ast.Call) and isinstance(node.value.func,ast.Name) and node.value.func.id=='main')]
 ng={'__file__':str(src),'__name__':'c19_neon_gen'};exec(compile(tree,str(src),'exec'),ng)
 meta={o['name']:o for o in ng['OPS']}
 checks=[];negative=[];ncases={};(OUT/'coq').mkdir()
 for op in sorted(a):
  datasets=[]
  for opt in ['O0','O2']:
   p72=OUT/f'neon-{op}-{opt}-72.out';p11=OUT/f'neon-{op}-{opt}-11.out'
   assert p72.read_bytes()==p11.read_bytes(),(op,opt,'QEMU difference')
   datasets.append(ng['read'](p72)[op])
  d0,d2=datasets;assert len(d0)==len(d2)==ng['expected_cases'](meta[op],64)
  rows=[]
  for x,y in zip(d0,d2):
   assert x[:2]==y[:2]
   rows.append('(%d, %s, %s, %s)'%(x[0],ng['Z'](x[1]),ng['Z'](x[2]),ng['Z'](y[2])))
  text='From Coq Require Import ZArith List Bool.\nFrom NeonLib Require Import NeonLib.\nImport ListNotations. Local Open Scope Z_scope.\n'+ng['model_ok'](meta[op])+'\nDefinition dt : list (Z * list Z * list Z * list Z) := [\n'+';\n'.join(rows)+'].\nDefinition chk (t : Z * list Z * list Z * list Z) : bool := let \'(im,i,o0,o2) := t in ok im i o0 && ok im i o2.\nLemma all_ok : forallb chk dt=true. Proof. vm_compute. reflexivity. Qed.\n'
  path=OUT/'coq'/('Neon_'+op+'.v');path.write_text(text);checks.append(('check-neon-'+op,path));ncases[op]=len(rows)
  if op=='vsqrtq_f32':
   x,y=d0[0],d2[0];mut=list(x[2]);mut[0]^=1
   bad='(%d, %s, %s, %s)'%(x[0],ng['Z'](x[1]),ng['Z'](mut),ng['Z'](y[2]))
   path=OUT/'coq/NegativeNeon.v';path.write_text(text.replace(rows[0],bad,1));negative.append(('negative-neon',path))
 status['neon_cases']=ncases
 # Relocate only the pinned generator sources, supplying their original signature inventory.
 gr=OUT/'genroot';shutil.copytree(LIB/'rvv',gr/'lib/rvv');shutil.copyfile(INV,gr/'inventory.json')
 gd=gr/'lib/rvv/difftest';sys.path.insert(0,str(gd))
 G=load('gen_difftest',gd/'gen_difftest.py')
 copy_header=PROOF/'lower-rvv/qcp_rvv_ptr_ops.h'
 copy_text=copy_header.read_text()
 copy_body=next(l for l in copy_text.splitlines() if l.startswith('static inline void qcp_p_copy_vfloat32m8_t('))
 G.COPY_SOURCES.clear()
 G.COPY_SOURCES['qcp_p_copy_vfloat32m8_t']=dict(path=str(copy_header),sha256=hashlib.sha256(copy_header.read_bytes()).hexdigest(),body=copy_body)
 G.SIGS['qcp_p_copy_vfloat32m8_t']='void qcp_p_copy_vfloat32m8_t(vfloat32m8_t *qcp_r, const vfloat32m8_t *qcp_a)' 
 # The kernel always loads with positive VL. Preserve zero-prefix model cases
 # without evaluating an indeterminate intrinsic return, and save only the
 # defined active prefix for ordinary tail-agnostic loads.
 original_mem_generator=G.gen_mem_c
 def active_load_generator(name,spec,ret,params,iname):
  text=original_mem_generator(name,spec,ret,params,iname)
  if spec['shape']=='load':
   assert name=='qcp_p_vle32_v_f32m8'
   anchor='  vfloat32m8_t d = '
   assert text.count(anchor)==1
   text=text.replace(anchor,'  if (vl == 0) { emit("'+name+'", OB, 32, 0); return; }\n'+anchor)
   assert text.count('LANES(32,m8)')==2
   text=text.replace('LANES(32,m8)','(size_t)vl')
  return text
 G.gen_mem_c=active_load_generator
 selected={n:G.OPS[n] for n in bn};G.OPS.clear();G.OPS.update(selected)
 C=load('c19_rvv_gen_coq',gd/'gen_coq.py')
 (OUT/'rvv_dt.c').write_text(G.gen_c())
 run('build-rvv',[TOOLS/'ziglang/zig','cc','-target','riscv64-linux-musl','-mcpu=baseline_rv64+v',
  '-O2','-static','-ffp-contract=off','-fno-fast-math',OUT/'rvv_dt.c','-o',OUT/'rvv'])
 shutil.copyfile(LIB/'rvv/DiffLib.v',PROOF/'coq/VektoRvv/DiffLib.v')
 coq('rvv-DiffLib',PROOF/'coq/VektoRvv/DiffLib.v')
 status['rvv_cases']={}
 for v in [128,256,512]:
  cases=G.make_cases(v,20261112);inp='\n'.join(G.case_line(c) for c in cases)+'\n'
  (OUT/f'cases{v}.txt').write_text(inp)
  cpu=f'rv64,v=true,vlen={v},vext_spec=v1.0'
  outputs=[]
  for label,q,extra in [('72',TOOLS/'qemu-riscv64-static',''),('11',TOOLS/'qemu-11.1.3-dl/x/usr/bin/qemu-riscv64',''),('ta1',TOOLS/'qemu-riscv64-static',',rvv_ta_all_1s=true,rvv_ma_all_1s=true')]:
   out=run_qemu(f'rvv{v}-'+label,[q,'-cpu',cpu+extra,OUT/'rvv'],stdin=inp).stdout
   outputs.append([line.split() for line in out.splitlines()])
  assert len(outputs[0])==len(outputs[1])==len(outputs[2])==len(cases)
  by={}
  for c,x,y in zip(cases,outputs[0],outputs[2]):
   n=c['op'];assert x[0]==y[0]==n
   xx=[int(t) for t in x[1:]];yy=[int(t) for t in y[1:]]
   sh=G.OPS[n]['shape'];k=c['vl'] if sh in ['map','mu','load'] else len(xx)
   zz=[int(t) for t in outputs[1][len([r for rs in by.values() for r in rs])][1:]]
   assert xx[:k]==yy[:k]==zz[:k],(v,n,'defined lanes disagree across emulators')
   by.setdefault(n,[]).append((c,xx))
  assert set(by)==bn
  for n,rows in by.items():
   cs=[c for c,x in rows];outs=[x if G.OPS[n]['shape']!='vsetvl' else [x[1]] for c,x in rows]
   txt,cnt=C.op_file(n,v,cs,outs)
   path=OUT/'coq'/f'Rvv{v}_{n}.v';path.write_text(txt);checks.append((f'check-rvv{v}-'+n,path))
   status['rvv_cases'][f'{v}:{n}']=cnt
   if v==128 and n=='qcp_p_vle32_v_f32m8':
    bad=[list(x) for x in outs];idx=next(i for i,c in enumerate(cs) if c['vl']>0);bad[idx][0]^=1
    txt,_=C.op_file(n,v,cs,bad);path=OUT/'coq/NegativeRvv.v';path.write_text(txt);negative.append(('negative-rvv',path))
 with ThreadPoolExecutor(max_workers=JOBS) as pool:list(pool.map(lambda item:coq(*item),checks))
 for label,path in negative:
  result=coq(label,path,expected=None)
  assert result.returncode==1 and 'Unable to unify' in result.stdout+result.stderr,(label,'negative control did not fail as a proof mismatch')
 status['negative_controls_rejected']=len(negative)
 audit=['Require '+ ' '.join('C19IntrinsicCheck.'+path.stem for _,path in checks)+'.']
 audit += ['Print Assumptions C19IntrinsicCheck.'+path.stem+('.all_ok.' if path.stem.startswith('Neon_') else '.ok.') for _,path in checks]
 ap=OUT/'coq/Assumptions.v';ap.write_text('\n'.join(audit)+'\n')
 result=coq('model-assumptions',ap)
 allowed={line.split('#')[0].strip() for line in (PKG/'deps/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if line.split('#')[0].strip()}
 names=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',result.stdout+result.stderr,re.M))-{'Axioms'}
 assert not names-allowed,names-allowed
 status['assumption_blocks']=result.stdout.count('Axioms:')+result.stdout.count('Closed under the global context')
 assert status['assumption_blocks']==19
 status.update(passed=True,partial=False,rc=0,checked_model_files=len(checks))
except Exception as error:status['error']=repr(error);__import__('traceback').print_exc()
finally:
 status['seconds']=time.monotonic()-start
 status['dependency_sha256']={str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in [NGEN/'gen_chk.py',NGEN/'neon_table.py',INV,LIB/'neon/difftest/neon_dt.c',LIB/'rvv/gen_rvv.py',LIB/'rvv/difftest/gen_difftest.py',LIB/'rvv/difftest/gen_coq.py',LIB/'rvv/DiffLib.v']}
 (OUT/'status.json').write_text(json.dumps(status,indent=2)+'\n')
print(json.dumps({k:v for k,v in status.items() if k in ['rc','passed','seconds','error','checked_model_files']}),flush=True)
sys.exit(status['rc'])
