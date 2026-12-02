from environment import repo_root
"""Fresh per-intrinsic tests using pinned published provider sources and generators.
Checks up to 64 deterministic cases per used operation, three RVV VLENs and tail policies.
"""
import pathlib,subprocess,os,sys,shutil,json,re,concurrent.futures,importlib.util
P=pathlib.Path(__file__).resolve().parents[1];R=repo_root(P)
# Paths set by the package caller, so this module itself never modifies a provider.
def run(rd,coq,jobs=32,package=None):
 p=pathlib.Path(package or P).resolve();r=repo_root(p);l=r/'build/e2e3-workers-20261106/intrinsics-v1.6';t=r/'research/sol-pipeline-comparison-20261030/tools'
 rd=pathlib.Path(rd).resolve();rd.mkdir(parents=True,exist_ok=True);coq=pathlib.Path(coq).resolve()
 flags=json.loads((r/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];records=[]
 env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(rd/'zigcache'),ZIG_LOCAL_CACHE_DIR=str(rd/'zigcache'))
 def call(cmd,log,inp=None,cc=False):
  q=subprocess.run([str(x) for x in cmd],input=inp,capture_output=True,timeout=600,env=env)
  (rd/(log+'.out')).write_bytes(q.stdout);(rd/(log+'.err')).write_bytes(q.stderr)
  assert q.returncode==0,(log,q.stderr.decode(errors='replace')[-1800:]);records.append({'command':[str(x) for x in cmd],'rc':q.returncode,'log':log});return q.stdout
 def ccompile(args,log):return call([t/'ziglang/zig','cc',*args,'-O2','-static','-ffp-contract=off','-lm'],log)
 def qcompile(path):
  cmd=['prlimit','--as=34359738368:34359738368','--','timeout','600',r/'.local/qcp/env-exec.sh',*flags,'-Q',coq/'NeonLib','NeonLib','-Q',coq/'VektoRvv','VektoRvv',path]
  q=subprocess.run([str(x) for x in cmd],cwd=path.parent,capture_output=True,timeout=630)
  path.with_suffix('.log').write_bytes(q.stdout+q.stderr);assert q.returncode==0,(path.name,(q.stdout+q.stderr).decode(errors='replace')[-1800:]);return {'command':[str(x) for x in cmd],'rc':q.returncode}
 # NEON: compile and execute provider C, then reuse its checker generator verbatim.
 neongen=r/'build/e2e3-workers-20261106/w31-intr-neon/work/gen'
 names=set(re.findall(r'\b(v\w+)\s*\(',(p/'impl/qs8-vmul-minmax-fp32.A-neon.c').read_text()))
 if not (rd/'neon-dt').exists():ccompile(['-target','aarch64-linux-musl',l/'neon/difftest/neon_dt.c','-o',rd/'neon-dt'],'neon-build')
 raw=((rd/'neon-hardware.out').read_bytes() if (rd/'neon-hardware.out').exists() else call([t/'qemu-aarch64-static',rd/'neon-dt','0'],'neon-hardware')).decode().splitlines();assert raw[0]=='FPCR 0'
 counts={};kept=['FPCR 0']
 for line in raw[1:]:
  if not line.strip():continue
  name=line.split()[0]
  if name in names and counts.get(name,0)<64:kept.append(line);counts[name]=counts.get(name,0)+1
 assert set(counts)==names,(names-set(counts));assert all(n>0 for n in counts.values())
 text='\n'.join(kept)+'\n';(rd/'neon-filtered.out').write_text(text)
 nd=rd/'neon-check';nd.mkdir(exist_ok=True)
 # Reuse the provider model-expression generator; our checker has an explicit
 # 64-case scope and one O2 result, so it does not claim the provider's full O0/O2 gate.
 sys.path.insert(0,str(neongen));gen={'__file__':str(neongen/'gen_chk.py')}
 source=(neongen/'gen_chk.py').read_text().rsplit('\nmain(*sys.argv[1:4])',1)[0]
 exec(compile(source,str(neongen/'gen_chk.py'),'exec'),gen)
 data=gen['read'](rd/'neon-filtered.out');tests=[]
 for op in gen['OPS']:
  name=op['name']
  if name not in names:continue
  rows=['('+str(imm)+', '+gen['Z'](xs)+', '+gen['Z'](ys)+')' for imm,xs,ys in data[name]]
  code='From Coq Require Import ZArith List Bool.\nFrom SimpleC.SL Require Import FloatLib.\nFrom NeonLib Require Import NeonLib.\nImport ListNotations.\nOpen Scope Z_scope.\n'+gen['model_ok'](op)+'\n'
  code+='Definition dt : list (Z * list Z * list Z) := ['+';\n'.join(rows)+'].\n'
  code+="Definition chk (t : Z * list Z * list Z) : bool := let '(imm,i,o) := t in ok imm i o.\nLemma all_ok : forallb chk dt = true.\nProof. vm_compute. reflexivity. Qed.\nPrint Assumptions all_ok.\n"
  path=nd/('Chk_'+name+'.v');path.write_text(code);tests.append(path)
 assert len(tests)==len(names)
 # RVV: copy exact published source files into the layout their generator expects.
 ctx=rd/'provider';(ctx/'lib').mkdir(parents=True,exist_ok=True);None if (ctx/'lib/rvv').exists() else shutil.copytree(l/'rvv',ctx/'lib/rvv')
 shutil.copyfile(r/'build/e2e3-workers-20261106/w32-intr-rvv-hvx/work/inventory.json',ctx/'inventory.json')
 sys.path.insert(0,str(ctx/'lib/rvv/difftest'))
 import gen_difftest as g
 import gen_coq as gc
 low=(p/'proof/lowered/rvv/qs8-vmul-minmax-fp32.Bopt-rvv.lowered.c').read_text()
 need=set(re.findall(r'\b(qcp_p_\w+|__riscv_vsetvl\w+)\s*\(',low))
 (rd/'rvv-generated.c').write_text(g.gen_c())
 ccompile(['-target','riscv64-linux-musl','-mcpu=baseline_rv64+v',rd/'rvv-generated.c','-o',rd/'rvv-dt'],'rvv-build')
 shutil.copyfile(l/'rvv/DiffLib.v',coq/'VektoRvv/DiffLib.v');records.append(qcompile(coq/'VektoRvv/DiffLib.v'))
 rvcounts={}
 for v in (128,256,512):
  allcases={}
  for c in g.make_cases(v,20261112):
   if c['op'] in need:allcases.setdefault(c['op'],[]).append(c)
  by={}
  for name,cs in allcases.items():
   if len(cs)<=64:by[name]=cs;continue
   picks={int(i*(len(cs)-1)/63) for i in range(64)}
   field='avl' if g.OPS[name]['shape']=='vsetvl' else 'vl'
   anchors={0,1,v//4-1,v//4,v//4+1,v//2-1,v//2,v//2+1}
   for val in anchors:
    hit=next((i for i,c in enumerate(cs) if c.get(field)==val),None)
    if hit is not None:picks.add(hit)
   by[name]=[cs[i] for i in sorted(picks)]
  assert set(by)==need,need-set(by)
  cases=[c for name,cs in sorted(by.items()) for c in cs];inp=('\n'.join(g.case_line(c) for c in cases)+'\n').encode()
  cpu=f'rv64,v=true,vlen={v},vext_spec=v1.0'
  out=call([t/'qemu-riscv64-static','-cpu',cpu,rd/'rvv-dt'],f'rvv{v}-hardware',inp).decode().splitlines()
  ta=call([t/'qemu-riscv64-static','-cpu',cpu+',rvv_ta_all_1s=true,rvv_ma_all_1s=true',rd/'rvv-dt'],f'rvv{v}-ta1',inp).decode().splitlines()
  q11=call([t/'qemu-11.1.3-dl/x/usr/bin/qemu-riscv64','-cpu',cpu,rd/'rvv-dt'],f'rvv{v}-q11',inp).decode().splitlines()
  assert out==q11 and len(out)==len(cases)==len(ta)
  for name,cs in sorted(by.items()):
   indices=[i for i,c in enumerate(cases) if c['op']==name];outs=[];taouts=[]
   for i in indices:
    assert out[i].split()[0]==name and ta[i].split()[0]==name
    nums=list(map(int,out[i].split()[1:]));tnums=list(map(int,ta[i].split()[1:]))
    if g.OPS[name]['shape']=='vsetvl':nums=[nums[1]];tnums=[tnums[1]]
    outs.append(nums);taouts.append(tnums)
   for policy,values in [('default',outs),('ta1',taouts)]:
    src,cnt=gc.op_file(name,v,cs,values,None);path=rd/f'Dt{v}_{name}_{policy}.v';path.write_text(src+'\nPrint Assumptions ok.\n');tests.append(path)
   rvcounts[f'{v}:{name}']=len(cs)
 with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:records.extend(pool.map(qcompile,tests))
 result={'jobs':jobs,'neon_cases_by_operation':counts,'rvv_cases_by_operation':rvcounts,'records':records,'scope':'64 evenly spaced provider cases plus VL/AVL boundary anchors per used operation; actual intrinsic bodies; Coq data regenerated'}
 (rd/'status.json').write_text(json.dumps(result,indent=2));return result
if __name__=='__main__':run(sys.argv[1],sys.argv[2],package=sys.argv[3])
