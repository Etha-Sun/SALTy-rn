#!/usr/bin/env python3
"""Fresh named-model differential evidence for precisely the used ISA operations."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import argparse,collections,hashlib,json,os,re,shutil,subprocess,sys,time,types
P=Path(__file__).resolve().parents[1]
NEON=['vdupq_n_u32','vaddq_u32','vcgtq_f32','vbslq_f32','vbslq_u32','vget_low_f32','vget_high_f32','vget_low_u32','vget_high_u32','vld1q_f32','vld1q_u32','vst1q_f32','vst1q_u32','vst1_f32','vst1_u32','vst1_lane_f32','vst1_lane_u32']
RVV=['__riscv_vsetvl_e32m8','qcp_p_vle32_v_f32m8','qcp_p_vmerge_vvm_f32m8','qcp_p_vmerge_vxm_u32m8','qcp_p_vmfgt_vv_f32m8_b4','qcp_p_vmv_v_x_u32m8','qcp_p_vse32_v_f32m8','qcp_p_vse32_v_u32m8']
def zl(x):return '['+';'.join(map(str,x))+']'
def neon_file(op,lines):
 rows=[]
 for line in lines:
  a,b=line.split('|');t=a.split();assert t[0]==op
  imm=int(t[1]);a=list(map(int,t[2:]));off=a.pop(0)if op.startswith(('vld','vst'))else 0
  rows.append((imm,off,a,list(map(int,b.split()))))
 x='(sublist 0 4 a)';y='(sublist 4 8 a)';z='(sublist 8 12 a)'
 fn='n_'+op
 if op=='vdupq_n_u32':expr=fn+' (hd 0 a)'
 elif op=='vaddq_u32' or op=='vcgtq_f32':expr=fn+' '+x+' '+y
 elif op.startswith('vbsl'):expr=fn+' '+x+' '+y+' '+z
 elif op.startswith('vget'):expr=fn+' a'
 elif op.startswith('vld'):
  expr=fn+' '+('(map of32 (sublist off (off+4) a))'if op.endswith('f32')else'(sublist off (off+4) a)')
 else:
  expr=fn+' a'+(' imm'if 'lane' in op else'')
  if op.endswith('f32'):expr='map bits32 ('+expr+')'
  width=1 if 'lane' in op else(4 if op.startswith('vst1q')else 2)
  sentinel=85 if op=='vst1_lane_u32'else 1431655765
  if op=='vst1_lane_u32':width=4
  expr=f'repeat {sentinel} (Z.to_nat off) ++ ({expr}) ++ repeat {sentinel} (Z.to_nat (24-off-{width}))'
 if op.startswith('vld'):
  typ='fp32'if op.endswith('f32')else'Z';vals='map of32 a'if typ=='fp32'else'a';rel='n_vld1q_'+('f32'if typ=='fp32'else'u32')+'_mix_rel'
  # All physical native cells are initialized. Logical holes only weaken the same shared mix relation.
  extra=f' && forallb (fun mask => if excluded_middle_informative ({rel} off (map (fun j => if Z.testbit mask (j mod 4) then Some (Znth j ({vals}) '+('(of32 0)'if typ=='fp32'else'0')+f') else None) (Zseq 0 16)) exp) then true else false) (Zseq 0 16)'
  # Avoid noncomputable proposition decisions; use the actual library boolean relation directly.
  extra=extra.replace('if excluded_middle_informative ('+rel, 'if '+('relb_ld1q_mix'if typ=='fp32'else'relb_ld1q_u32_mix')).replace(' exp) then',' exp then')
 else:extra=''
 head='''From Coq Require Import ZArith List Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import DiffLib.
Import ListNotations. Local Open Scope Z_scope.
'''
 # Chunking keeps Coq parser/VM memory bounded without altering the cases.
 body='Definition chk (c:Z*Z*list Z*list Z) : bool := let \'(imm,off,a,exp):=c in zl_eqb ('+expr+') exp'+extra+'.\n'
 for start in range(0,len(rows),100):
  k=start//100;body+=f'Definition cases{k}:list(Z*Z*list Z*list Z):=['+';\n'.join(f'({im},{off},{zl(a)},{zl(b)})'for im,off,a,b in rows[start:start+100])+f'].\nLemma ok{k}:forallb chk cases{k}=true. Proof. vm_compute. reflexivity. Qed.\n'
 return head+body,len(rows)
def rvv_adapter(lib):
 hdr=(P/'contracts/rvv/rvv_contracts_vlen128.h').read_text();hdr=re.sub(r'/\*.*?\*/','',hdr,flags=re.S)
 sigs={m[1]:m[0]+' '+m[1]+'('+m[2]+')'for m in re.findall(r'\b(void|size_t)\s+(\w+)\s*\(([^)]*)\)',hdr)}
 path=lib/'rvv/difftest/gen_difftest.py';s=path.read_text();old="SIGS = load_sigs(os.path.join(HERE, '..', '..', '..', 'inventory.json'))";assert s.count(old)==1
 m=types.ModuleType('gen_difftest');m.__file__=str(path);m.INJECTED_SIGS=sigs;exec(compile(s.replace(old,'SIGS = INJECTED_SIGS'),str(path),'exec'),m.__dict__);m.OPS={n:m.OPS[n]for n in RVV};sys.modules['gen_difftest']=m
 c=types.ModuleType('gen_coq');exec(compile((lib/'rvv/difftest/gen_coq.py').read_text(),'gen_coq.py','exec'),c.__dict__);return m,c

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--jobs',type=int,required=True);a=ap.parse_args();assert a.jobs==32
 r=a.run_dir.resolve();r.mkdir(parents=True,exist_ok=True);assert not any(r.iterdir())
 l=json.loads((P/'ledger.json').read_text());root=Path(l['repo_root']);lib=Path(l['shared_library']);t=root/'research/sol-pipeline-comparison-20261030/tools'
 env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(r/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(r/'zig-local'))
 status=dict(argv=sys.argv,cwd=os.getcwd(),partial=True,passed=False,records=[],cases={},scope='Used intrinsic native/model fidelity only; copy helpers covered separately')
 start=time.monotonic()
 def run(tag,cmd,inp=None,timeout=600,tries=1):
  cmd=['prlimit','--as=34359738368','--core=0','--','timeout','-k','10',str(timeout),*map(str,cmd)]
  for attempt in range(tries):
   q=subprocess.run(cmd,input=inp,capture_output=True,cwd=r,env=env)
   label=tag if tries==1 else tag+'-attempt'+str(attempt+1)
   (r/(label+'.stdout')).write_bytes(q.stdout);(r/(label+'.stderr')).write_bytes(q.stderr)
   status['records'].append(dict(label=label,argv=cmd,cwd=str(r),attempt=attempt+1,rc=q.returncode,stdin_sha256=hashlib.sha256(inp or b'').hexdigest(),stdout_sha256=hashlib.sha256(q.stdout).hexdigest(),stderr_sha256=hashlib.sha256(q.stderr).hexdigest()))
   if q.returncode==0:
    if tries>1:(r/(tag+'.stdout')).write_bytes(q.stdout)
    return q.stdout
  raise RuntimeError(tag+': '+q.stderr.decode(errors='replace')[-1200:])

 try:
  for rel in ['neon/difftest/neon_dt.c','rvv/difftest/rvv_dt.c','rvv/difftest/gen_difftest.py','rvv/difftest/gen_coq.py','rvv/gen_rvv.py','rvv/DiffLib.v']:
   h=hashlib.sha256((lib/rel).read_bytes()).hexdigest();assert l['shared_files_sha256'][rel]==h,rel
  for name,h in l['tool_sha256'].items():assert hashlib.sha256((t/name).read_bytes()).hexdigest()==h
  coq=r/'coq';coq.mkdir();neon=coq/'neon';rvv=coq/'rvv';neon.mkdir();rvv.mkdir()
  flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags'][2:]+['-Q',str(neon),'NeonLib','-Q',str(rvv),'VektoRvv']
  def cc(f):run('coq-'+f.stem,[root/'.local/qcp/env-exec.sh','coqc',*flags,f],timeout=600)
  for folder,files in [(neon,['neon/NeonLib.v']),(rvv,['rvv/RvvModel.v','rvv/DiffLib.v'])]:
   for rel in files:f=folder/Path(rel).name;shutil.copy2(lib/rel,f);cc(f)
  G,C=rvv_adapter(lib);(r/'rvv_dt.c').write_text(G.gen_c())
  status['generated_rvv_harness_sha256']=hashlib.sha256((r/'rvv_dt.c').read_bytes()).hexdigest()
  def build(task):
   isa,opt=task;b=r/(isa+'-'+opt);target=['-target','aarch64-linux-musl']if isa=='neon'else['-target','riscv64-linux-musl','-mcpu=baseline_rv64+v']
   run('build-'+isa+'-'+opt,[t/'ziglang/zig','cc',*target,'-'+opt,*l['compiler_flags'],(lib/'neon/difftest/neon_dt.c'if isa=='neon'else r/'rvv_dt.c'),'-o',b],timeout=900);return task,b
  with ThreadPoolExecutor(max_workers=32)as ex:bins=dict(ex.map(build,[(isa,opt)for isa in ['neon','rvv']for opt in ['O0','O2']]))
  files=[]
  for opt in ['O0','O2']:
   for op in NEON:
    out=run('neon-'+opt+'-'+op,[t/'qemu-aarch64-static',bins['neon',opt],'700',op],tries=5);lines=out.decode().splitlines();assert lines.pop(0)=='FPCR 0';assert lines;text,n=neon_file(op,lines);f=coq/('Neon_'+opt+'_'+op+'.v');f.write_text(text);files.append(f);status['cases'][f.stem]=n
  for vlen in [128,256,512]:
   cases=G.make_cases(vlen,20261111);inp=('\n'.join(G.case_line(c)for c in cases)+'\n').encode();(r/f'cases{vlen}.txt').write_bytes(inp)
   for opt in ['O0','O2']:
    out=run('rvv-'+opt+'-'+str(vlen),[t/'qemu-riscv64-static','-cpu',f'rv64,v=true,vlen={vlen},elen=64,vext_spec=v1.0',bins['rvv',opt]],inp,tries=5);rows=[line.split()for line in out.decode().splitlines()];assert len(rows)==len(cases)
    groups=collections.defaultdict(list)
    for c,row in zip(cases,rows):
     assert row.pop(0)==c['op'];o=list(map(int,row));n=c['op'];sh=G.OPS[n]['shape']
     if sh=='store':assert all(x==0xa5a5a5a5 for x in o[c['vl']:])
     if sh=='vsetvl':assert o[0]==c['avl'];o=[o[1]]
     groups[n].append((c,o))
    assert set(groups)==set(RVV)
    for op,cs in groups.items():
     text,n=C.op_file(op,vlen,[c for c,o in cs],[o for c,o in cs]);f=coq/('Rvv_'+opt+'_'+str(vlen)+'_'+op.replace('__riscv_','')+'.v');f.write_text(text);files.append(f);status['cases'][f.stem]=n
  with ThreadPoolExecutor(max_workers=32)as ex:list(ex.map(cc,files))
  status.update(partial=False,passed=True,rc=0,named_neon=len(NEON),named_rvv=len(RVV))
 except Exception as e:status.update(rc=1,error=str(e))
 finally:status['seconds']=round(time.monotonic()-start,3);(r/'status.json').write_text(json.dumps(status,indent=2)+'\n')
 print(json.dumps({k:status[k]for k in ['passed','rc','seconds']}));raise SystemExit(status['rc'])
if __name__=='__main__':main()
