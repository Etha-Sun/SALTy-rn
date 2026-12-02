#!/usr/bin/env python3
"""Compile and run the unmodified generated copy bodies on every native config."""
import argparse,concurrent.futures,json,os,pathlib,re,subprocess,sys
import run as original
P=pathlib.Path(__file__).resolve().parents[1]
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--native-dir',type=pathlib.Path,required=True);ap.add_argument('--run-dir',type=pathlib.Path,required=True);a=ap.parse_args();assert a.jobs==32
 r=a.run_dir.resolve();r.mkdir(parents=True);ns=json.loads((a.native_dir/'status.json').read_text());assert ns['passed']
 st=dict(argv=[sys.executable]+sys.argv,jobs=32,passed=False,commands=[],scope='actual generated copy bodies only',source_sha256=original.SHA(P/'difftest/copies.c'))
 env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(r/'zc'),ZIG_LOCAL_CACHE_DIR=str(r/'zc'))
 def execute(cmd,tag):
  cmd=original.emulator_command(cmd);z=subprocess.run(cmd,capture_output=True,timeout=300,env=env);(r/(tag+'.stdout')).write_bytes(z.stdout);(r/(tag+'.stderr')).write_bytes(z.stderr);return dict(argv=cmd,rc=z.returncode,tag=tag)
 try:
  src=(P/'difftest/copies.c').read_text()
  headers=['proof/lowered/neon/qcp_neon_ptr_ops.h','proof/lowered/rvv/qcp_rvv_ptr_ops.h']
  assert all('#include "../'+h+'"' in src for h in headers)
  funcs=['qcp_copy_int32x4_t','qcp_copy_float32x4_t','qcp_p_copy_vint32m4_t','qcp_p_copy_vfloat32m4_t']
  assert all(re.search(r'\b'+f+r'\s*\(&',src) for f in funcs)
  assert not re.search(r'\b(?:void|int)\s+qcp_(?:p_)?copy_\w+\s*\(',src)
  def build(pair):
   isa,opt=pair;cmd=[original.TOOLS/'ziglang/zig','cc','-target',('aarch64' if isa=='neon' else 'riscv64')+'-linux-musl','-'+opt,'-ffp-contract=off','-static']
   cmd+=['-DTEST_NEON=1'] if isa=='neon' else ['-mcpu=baseline_rv64+v']
   return execute(cmd+[P/'difftest/copies.c','-o',r/(isa+'_'+opt)],'build_'+isa+'_'+opt)
  with concurrent.futures.ThreadPoolExecutor(max_workers=32) as ex:st['commands']+=list(ex.map(build,[(i,o) for i in ['neon','rvv'] for o in ['O0','O2']]))
  assert all(x['rc']==0 for x in st['commands'])
  configs=[]
  for i,row in enumerate(ns['commands'][4:]):
   old=row['argv'];isa='neon' if 'neon_' in pathlib.Path(old[-3]).name else 'rvv';opt=pathlib.Path(old[-3]).name.split('_')[-1];configs.append((old[:-3]+[str(r/(isa+'_'+opt))],'run_'+str(i)))
  with concurrent.futures.ThreadPoolExecutor(max_workers=32) as ex:st['commands']+=list(ex.map(lambda x:execute(*x),configs))
  assert len(configs)==16 and all(x['rc']==0 for x in st['commands'])
  st.update(passed=True,configs=16,rounds=16,helpers=funcs,header_sha256={h:original.SHA(P/h) for h in headers});print('PASS generated copy bodies: 16 native configurations')
 finally:(r/'status.json').write_text(json.dumps(st,indent=2)+'\n')
if __name__=='__main__':main()
