#!/usr/bin/env python3
"""Fresh selected-operation QEMU/model checks; release generators and C bodies are pinned inputs."""
import argparse,concurrent.futures as cf,hashlib,importlib.util,json,os,re,shutil,subprocess,sys,time,types
from pathlib import Path
sys.dont_write_bytecode=True
ROOT=Path('/srv/home/yuechunsun/tools/lean')
LIB=ROOT/'build/e2e3-workers-20261106/intrinsics-v1.6'
TOOLS=ROOT/'research/sol-pipeline-comparison-20261030/tools'
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'proof'))
from coq_pool import slot
from assumptions import audit

def zl(xs):return '['+';'.join(str(x) for x in xs)+']'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
class Runner:
 def __init__(self,a):
  self.a=a;self.d=a.run_dir.resolve();self.d.mkdir(parents=True,exist_ok=True);self.records=[]
  self.env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(self.d/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(self.d/'zig-local'))
  self.status={'argv':[sys.executable,*sys.argv],'jobs':32,'stage':'intrinsic_model_difftest','c_kernel_proved':False,'finished':False,'rc':None,'commands':self.records,'coverage':{}}
  self.save()
 def save(self):(self.d/'status.json').write_text(json.dumps(self.status,indent=2)+'\n')
 def run(self,cmd,label,timeout=1800,stdin=None,negative=False,coq=False):
  logfile=self.d/(label+'.log');logfile.parent.mkdir(parents=True,exist_ok=True);t=time.monotonic()
  with logfile.open('w') as out:
   f=open(stdin) if stdin else None
   try:
    if coq:
     with slot():r=subprocess.run([str(x) for x in cmd],cwd=self.d,env=self.env,stdin=f,stdout=out,stderr=subprocess.STDOUT,timeout=timeout+10)
    else:r=subprocess.run([str(x) for x in cmd],cwd=self.d,env=self.env,stdin=f,stdout=out,stderr=subprocess.STDOUT,timeout=timeout+10)
   finally:
    if f:f.close()
  self.records.append({'argv':[str(x) for x in cmd],'rc':r.returncode,'seconds':round(time.monotonic()-t,3),'log':str(logfile)})
  if negative:
   assert r.returncode==1 and 'Unable to unify' in logfile.read_text(),label
  else:assert r.returncode==0,(label,r.returncode)
  return logfile
 def coq(self,p,flags,negative=False):
  cmd=['timeout','1800','prlimit','--as=34359738368','--',ROOT/'.local/qcp/env-exec.sh',*flags,p]
  log=self.run(cmd,str(p.relative_to(self.d)).removesuffix('.v'),negative=negative,coq=True)
  if not negative and 'Print Assumptions' in p.read_text():audit(log.read_text(),1)
 def build(self,side,generated=None):
  src=generated if generated else LIB/side/'difftest'/('neon_dt.c' if side=='neon' else 'rvv_dt.c')
  for opt in ['O0','O2']:
   target=['-target','aarch64-linux-musl'] if side=='neon' else ['-target','riscv64-linux-musl','-mcpu=generic_rv64+m+a+f+d+c+v']
   self.run([TOOLS/'ziglang/zig','cc',*target,'-'+opt,'-static','-ffp-contract=off',src,'-o',self.d/(side+'_'+opt)],'build-'+side+'-'+opt)
 def flags(self,dir,ns):
  return json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags']+['-Q',str(dir),ns]
 def rvv(self):
  p=LIB/'rvv/difftest/gen_difftest.py'
  # The release includes the complete signature/spec table. Its original runner
  # refers to the build-time parent inventory, which is not in the snapshot.
  src=p.read_text().replace("SIGS = load_sigs(os.path.join(HERE, '..', '..', '..', 'inventory.json'))", "SIGS = {k:v['signature'] for k,v in json.load(open(os.path.join(HERE,'..','rvv_ops.json')))['ops'].items()}")
  g={'__name__':'c08_release_generator','__file__':str(p)};exec(compile(src,str(p),'exec'),g)
  calls=set(re.findall(r'\b(qcp_p_\w+|__riscv_vsetvl\w+)\s*\(',self.a.rvv_lowered.read_text()))
  table=json.loads((LIB/'rvv/rvv_ops.json').read_text())['ops']
  assert calls<=set(table)
  for n in calls:assert g['OPS'][n]==table[n]['spec']
  g['OPS']={n:g['OPS'][n] for n in sorted(calls)}
  module=types.ModuleType('gen_difftest');module.__dict__.update(g);sys.modules['gen_difftest']=module
  spec=importlib.util.spec_from_file_location('c08_release_coq',p.with_name('gen_coq.py'));c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c)
  native=self.d/'rvv_selected.c';native.write_text(g['gen_c']());self.status['generated_rvv_c_sha256']=sha(native)
  self.build('rvv',native);base=self.d/'rvv-model';base.mkdir();flags=self.flags(base,'VektoRvv')
  for f in ['RvvModel.v','DiffLib.v']:
   shutil.copyfile(LIB/'rvv'/f,base/f);self.coq(base/f,flags)
  positive=[];negative=[];coverage={}
  for v in [128,256,512]:
   cases=g['make_cases'](v,20261111);assert {x['op'] for x in cases}==calls
   inp=self.d/f'cases-rvv{v}.txt';inp.write_text('\n'.join(g['case_line'](x) for x in cases)+'\n')
   outs=[]
   for opt,version,tail in [('O0','7',False),('O2','7',False),('O0','11',False),('O2','11',False),('O2','7',True)]:
    q=TOOLS/'qemu-riscv64-static' if version=='7' else TOOLS/'qemu-11.1.3-dl/x/usr/bin/qemu-riscv64'
    cpu=f'rv64,v=true,vlen={v},vext_spec=v1.0'+(',rvv_ta_all_1s=true,rvv_ma_all_1s=true' if tail else '')
    log=self.run([q,'-cpu',cpu,self.d/('rvv_'+opt)],f'rvv{v}-{opt}-q{version}-ta{int(tail)}',stdin=inp)
    rows=[line.split() for line in log.read_text().splitlines()];assert len(rows)==len(cases);outs.append(rows)
   # Only defined lanes may be compared across register allocations.
   # Tail-agnostic values are intentionally absent from the model observation.
   by={};vset_tables=[{} for _ in outs]
   for index,(case,row,trow) in enumerate(zip(cases,outs[0],outs[4])):
    name=case['op'];assert row[0]==trow[0]==name
    x=list(map(int,row[1:]));y=list(map(int,trow[1:]));shape=g['OPS'][name]['shape']
    size=len(x) if shape in ['copy','vsetvl','vsetvlmax','store'] else case['vl']
    if shape=='vsetvl':
     N=v*g['OPS'][name]['lmul']//g['OPS'][name]['sew'];avl=case['avl']
     for ci,stream in enumerate(outs):
      r=list(map(int,stream[index][1:]));vl=r[1]
      assert r[0]==avl and (vl==avl if avl<=N else vl==N if 2*N<=avl else (avl+1)//2<=vl<=N)
      assert vset_tables[ci].setdefault(avl,vl)==vl
      by.setdefault(name,[]).append((case,[vl]))
     continue
    assert all(list(map(int,stream[index][1:]))[:size]==x[:size] for stream in outs[1:]),(name,'defined-lane disagreement',case)
    observed=[x[1]] if shape=='vsetvl' else x
    by.setdefault(name,[]).append((case,observed))
   for name,rows in sorted(by.items()):
    coverage[f'{v}:{name}']={'cases':len(rows),'model':table[name]['spec'].get('fn',table[name]['spec']['shape'])}
    for chunk in range(0,len(rows),128):
     part=rows[chunk:chunk+128];cs=[x for x,y in part];os_=[y for x,y in part];text,count=c.op_file(name,v,cs,os_)
     assert count==len(part)
     f=base/f'V{v}_{name}_{chunk}.v';f.write_text(text+'\nPrint Assumptions ok.\n');positive.append(f)
    i=next(i for i,(case,obs) in enumerate(rows) if obs and (case.get('vl',1)>0 or g['OPS'][name]['shape'] in ['copy','vsetvlmax']))
    case,obs=rows[i];changed=list(obs);changed[0]^=1;text,count=c.op_file(name,v,[case],[changed])
    f=base/f'Negative_{v}_{name}.v';f.write_text(text);negative.append(f)
  with cf.ThreadPoolExecutor(max_workers=32) as ex:list(ex.map(lambda f:self.coq(f,flags),positive))
  with cf.ThreadPoolExecutor(max_workers=32) as ex:list(ex.map(lambda f:self.coq(f,flags,True),negative))
  self.status['coverage']['rvv']=coverage;self.status['rvv_model_files']=len(positive);self.save()
 def neon(self):
  body=self.a.neon_lowered.read_text();calls=set(re.findall(r'\bqcpo_(\w+)\s*\(',body))
  source=(LIB/'neon/difftest/neon_dt.c').read_text();metadata={}
  for name in calls:
   match=re.search(r'static void run_'+re.escape(name)+r'\(void\) \{(.*?)^\}',source,re.S|re.M);assert match,name
   text=match[1]
   dims={int(i):int(n) for i,n in re.findall(r'uint64_t l(\d+)\[(\d+)\]',text)}
   ctypes={int(i):t for t,i in re.findall(r'\b(\w+_t) a(\d+)\s*;',text)}
   sentinel=re.search(r'uint64_t s\s*=\s*(0x[0-9A-Fa-f]+|[0-9]+)',text) or re.search(r'memset\(buf2,\s*(0x[0-9A-Fa-f]+|[0-9]+)',text)
   sentinel=int(sentinel[1],0)&255 if sentinel else None
   if name.startswith('vst1'):assert sentinel is not None,name
   metadata[name]=(dims,ctypes,sentinel)
  self.build('neon');streams=[]
  for opt,version in [('O0','7'),('O2','7'),('O0','11'),('O2','11')]:
   q=TOOLS/'qemu-aarch64-static' if version=='7' else TOOLS/'qemu-11.1.3-dl/x/usr/bin/qemu-aarch64'
   log=self.run([q,self.d/('neon_'+opt),'700'],f'neon-{opt}-q{version}')
   selected=[]
   for line in log.read_text().splitlines():
    if line.split()[0] in calls:selected.append(line)
   assert selected;streams.append(selected)
  assert all(x==streams[0] for x in streams),'NEON optimization/QEMU disagreement'
  rows={n:[] for n in calls}
  for line in streams[0]:
   left,right=line.split('|');fields=left.split();name=fields[0];imm=int(fields[1]);values=list(map(int,fields[2:]));observed=list(map(int,right.split()));dims,ctypes,sentinel=metadata[name]
   if name=='vld1_s8':
    offset=values[0];data=[x if x<128 else x-256 for x in values[1:]];assert len(data)==16
    expr=f'n_vld1_s8 (sublist {offset} {offset+8} {zl(data)})'
   else:
    offset=values.pop(0) if name.startswith('vst1') else None
    args=[]
    for i,count in sorted(dims.items()):
     data=values[:count];values=values[count:];assert len(data)==count
     typ=ctypes[i]
     if re.fullmatch(r'int\d+_t',typ):
      width=int(re.search(r'\d+',typ)[0]);data=[x if x<2**(width-1) else x-2**width for x in data]
     args.append(zl(data) if 'x' in typ else str(data[0]))
    assert not values,(name,len(values));expr='n_'+name+' '+' '.join('('+x+')' for x in args)
    if name=='vext_s8' or name.startswith('vst1_lane'):expr+=' '+str(imm)
    if offset is not None:
     size={'vst1q_s8':16,'vst1_s8':8,'vst1_lane_u32':4,'vst1_lane_u16':2,'vst1_lane_s8':1}[name]
     assert len(observed)>=offset+size
     assert all(x==sentinel for j,x in enumerate(observed) if not offset<=j<offset+size),(name,'footprint')
     observed=observed[offset:offset+size];expr='map w8 ('+expr+')'
   rows[name].append((expr,observed))
  base=self.d/'neon-model';base.mkdir();flags=self.flags(base,'NeonLib')
  shutil.copyfile(LIB/'neon/NeonLib.v',base/'NeonLib.v');self.coq(base/'NeonLib.v',flags)
  positive=[];negative=[]
  header='From Coq Require Import ZArith List.\nFrom AUXLib Require Import ListLib.\nFrom NeonLib Require Import NeonLib.\nImport ListNotations.\nOpen Scope Z_scope.\n'
  for name,items in sorted(rows.items()):
   assert items
   for chunk in range(0,len(items),128):
    selected=items[chunk:chunk+128];expected='['+';\n'.join(e for e,o in selected)+']';observed='['+';\n'.join(zl(o) for e,o in selected)+']'
    text=header+f'Definition actual : list (list Z) := {expected}.\nDefinition observed : list (list Z) := {observed}.\nLemma ok : actual=observed.\nProof. vm_compute. reflexivity. Qed.\nPrint Assumptions ok.\n'
    f=base/f'{name}_{chunk}.v';f.write_text(text);positive.append(f)
   expr,obs=items[0];changed=list(obs);changed[0]^=1
   f=base/f'Negative_{name}.v';f.write_text(header+f'Lemma rejected : ({expr})={zl(changed)}.\nProof. vm_compute. reflexivity. Qed.\n');negative.append(f)
  with cf.ThreadPoolExecutor(max_workers=32) as ex:list(ex.map(lambda f:self.coq(f,flags),positive))
  with cf.ThreadPoolExecutor(max_workers=32) as ex:list(ex.map(lambda f:self.coq(f,flags,True),negative))
  self.status['coverage']['neon']={n:{'cases':len(items),'model':'n_'+n} for n,items in sorted(rows.items())};self.status['neon_model_files']=len(positive);self.save()

def main():
 p=argparse.ArgumentParser(allow_abbrev=False);p.add_argument('--jobs',type=int,default=32);p.add_argument('--run-dir',type=Path,required=True)
 p.add_argument('--neon-lowered',type=Path,required=True);p.add_argument('--rvv-lowered',type=Path,required=True);p.add_argument('--only-side',choices=['rvv','neon'])
 a=p.parse_args()
 if a.jobs!=32:p.error('--jobs 32 required')
 if a.run_dir.exists() and any(a.run_dir.iterdir()):p.error('empty run directory required')
 r=Runner(a);t=time.monotonic()
 try:
  if a.only_side!='neon':r.rvv()
  if a.only_side!='rvv':r.neon()
  r.status.update(rc=3 if a.only_side else 0,partial=bool(a.only_side),finished=True,passed=not bool(a.only_side),selected_checks_passed=True)
 except Exception as e:
  r.status.update(rc=1,finished=True,passed=False,error=repr(e));print(repr(e),file=sys.stderr)
 r.status['seconds']=round(time.monotonic()-t,3);r.save();return r.status['rc']
if __name__=='__main__':raise SystemExit(main())
