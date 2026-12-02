#!/usr/bin/env python3
"""Replay the seven frozen minimal NaN witnesses using pinned QEMU11 engines."""
from pathlib import Path
import argparse,concurrent.futures as cf,hashlib,importlib.util,json,os,subprocess,sys,time
P=Path(__file__).resolve().parents[2];ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=8,choices=[8,32]);ap.add_argument('--run-dir',type=Path,required=True);a=ap.parse_args();D=a.run_dir.resolve();D.mkdir(parents=True,exist_ok=False);start=time.monotonic();spec=importlib.util.spec_from_file_location('frozen_original',P/'difftest/original_replay.py');K=importlib.util.module_from_spec(spec);spec.loader.exec_module(K);sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();pins={n:sha(Path(f))for n,f in K.ENVIRONMENT['native_tools'].items()};pins.update({n:sha(P/n)for n in ['difftest/original_kernel.c','difftest/original_replay.py']});assert pins==json.load(open(P/'difftest/tool-pins.json'));assert all(sha(P/'impl'/f)==h for f,h in K.SOURCE_SHA.items());cases=K.cex_cases(False)[:7];assert all(c['mr']==c['n']==c['k']==c['e']==1 and c['nr']==c['cn']==8 and c['kind']=='difference'for c in cases);frozen=json.load(open(P/'cex/expected.json'));assert cases==frozen['cases']['gemm'][:7];K.write_input(D/'gemm.in',cases,False);input_sha=sha(D/'gemm.in');S=dict(argv=[sys.executable,*sys.argv],jobs=a.jobs,rc=1,formal_complete=False,scope='seven frozen minimal NaN witnesses, original harness and kernel bodies, pinned QEMU11; other historical regressions are outside this component',tools=pins,commands=[],input_sha256=input_sha,cases=[c['name']for c in cases],results={},attempt_finished=False)
def run(cmd,label,env=None):
 t=time.monotonic();r=subprocess.run(cmd,capture_output=True,text=True,env=env,timeout=180);(D/(label+'.stdout')).write_text(r.stdout);(D/(label+'.stderr')).write_text(r.stderr);return dict(argv=cmd,rc=r.returncode,seconds=time.monotonic()-t),r.stdout

def build(task):
 side,opt=task;cache=D/(side+opt+'-cache');env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(cache),ZIG_LOCAL_CACHE_DIR=str(cache));cmd=[str(K.ZIG),'cc','-target','riscv64-linux-musl'if side=='rvv'else'aarch64-linux-musl']
 if side=='rvv':cmd+=['-mcpu=baseline_rv64+v','-DSIDE_RVV']
 dest=D/(side+'_'+opt);cmd+=['-'+opt,'-ffp-contract=off','-fno-fast-math','-fno-strict-aliasing','-static',str(P/'difftest/original_kernel.c'),'-o',str(dest),'-lm'];r,_=run(cmd,'build-'+side+opt,env);return side,opt,dest,r
with cf.ThreadPoolExecutor(max_workers=a.jobs)as pool:built=list(pool.map(build,[(s,o)for s in ['neon','rvv']for o in ['O0','O2']]))
for side,opt,dest,r in built:S['commands'].append(r);assert not r['rc']
tasks=[(side,opt,k,cmd)for side,opt,dest,_ in built for k,cmd in K.configs(dest,side).items()if k.startswith('q11')]
def test(task):
 side,opt,config,cmd=task;key='gemm_'+side+'_'+opt+'_'+config;r,out=run(cmd+[str(D/'gemm.in')],key);assert not r['rc'],(key,r['rc']);rows=[json.loads(l)for l in out.splitlines()];assert rows==frozen['results'][key][:7],key;return key,rows,r
with cf.ThreadPoolExecutor(max_workers=a.jobs)as pool:
 for key,rows,r in pool.map(test,tasks):S['commands'].append(r);S['results'][key]=rows
for opt in ['O0','O2']:
 aa=S['results']['gemm_neon_'+opt+'_q11']
 for v in [128,256,512]:
  bb=S['results']['gemm_rvv_'+opt+'_q11_v'+str(v)]
  for i in range(7):assert any(x!=y for x,y in zip(aa[i]['bits'],bb[i]['bits'])),(opt,v,cases[i]['name'])
assert sha(D/'gemm.in')==input_sha;S.update(rc=0,passed=True,attempt_finished=True,original_counterexamples_reproduced=True,seconds=time.monotonic()-start);(D/'status.json').write_text(json.dumps(S,indent=2)+'\n');print('minimal frozen NaN witnesses',len(tasks),'configurations',len(cases),'each');sys.exit(0)
