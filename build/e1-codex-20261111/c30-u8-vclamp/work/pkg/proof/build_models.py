#!/usr/bin/env python3
"""Fresh dependency-ordered model and strategy compilation, with finite process budgets."""
import argparse,pathlib,json,subprocess,os,time,resource,shutil,concurrent.futures
p=argparse.ArgumentParser();p.add_argument('--repo',type=pathlib.Path,required=True);p.add_argument('--library',type=pathlib.Path,required=True);p.add_argument('--run-dir',type=pathlib.Path,required=True);p.add_argument('--jobs',type=int,default=8);a=p.parse_args()
root=a.repo.resolve();lib=a.library.resolve();rd=a.run_dir.resolve();rd.mkdir(parents=True,exist_ok=False);pkg=pathlib.Path(__file__).resolve().parents[1];commands=[]
flags=[]
for ns in ['C30','VektoRvv','NeonLib','C30Strategies','u8_mixed']:
 (rd/ns).mkdir();flags+=['-Q',str(rd/ns),ns]
env=dict(os.environ,VEKTO_REPO_ROOT=str(root))
def run(label,argv,mem=32):
 cmd=['timeout','600','prlimit',f'--as={mem*2**30}','--',*map(str,argv)];t=time.monotonic();r=subprocess.run(cmd,capture_output=True,text=True,env=env)
 (rd/(label+'.log')).write_text(r.stdout+r.stderr);commands.append({'label':label,'argv':cmd,'rc':r.returncode,'wall_seconds':time.monotonic()-t,'maxrss_children_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'memory_gib':mem,'timeout_seconds':600});assert r.returncode==0,label
 return r.stdout
def coq(ns,name):return run(name,['python3',pkg/'proof/coqc.py',*flags,rd/ns/(name+'.v')])
def layer(items):
 with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:list(ex.map(lambda t:coq(*t),items))
try:
 for ns,src in [('VektoRvv',lib/'rvv/RvvModel.v'),('NeonLib',lib/'neon/NeonLib.v'),('NeonLib',lib/'neon/NeonLibFacts.v'),('NeonLib',lib/'neon/NeonMixedU8.v')]:shutil.copyfile(src,rd/ns/src.name)
 for src in (pkg/'proof/coq').glob('*.v'):shutil.copyfile(src,rd/'C30'/src.name)
 layer([('VektoRvv','RvvModel'),('NeonLib','NeonLib'),('C30','Fast')])
 layer([('NeonLib','NeonLibFacts'),('C30','Spec'),('C30','Witness')])
 layer([('NeonLib','NeonMixedU8'),('C30','RvvFacts'),('C30','NeonFacts'),('C30','Memory')])
 if (rd/'C30/MixedFacts.v').exists():layer([('C30','MixedFacts')])
 layer([('C30','NeonAuto')])
 for ns,path,stem,proof in [('C30Strategies',pkg/'proof/strategies/c30_array.strategies','c30_array',pkg/'proof/coq/c30_array_strategy_proof.v'),('C30Strategies',pkg/'proof/strategies/c30_compare_array.strategies','c30_compare_array',pkg/'proof/coq/c30_compare_array_strategy_proof.v'),('u8_mixed',lib/'neon/strategies/u8_mixed.strategies','u8_mixed',lib/'neon/strategies/u8_mixed_strategy_proof.v')]:
  run('strategy-'+ns+'-'+stem,[root/'.local/qcp/env-exec.sh','StrategyCheck','--arch=64','--endian=little','--no-exec-info','--input-file='+str(path),'--coq-output-dir='+str(rd/ns),'--coq-logic-path='+ns],64)
  shutil.copyfile(proof,rd/ns/(stem+'_strategy_proof.v'));coq(ns,stem+'_strategy_goal');coq(ns,stem+'_strategy_proof')
 status={'passed':True,'proof_complete':False,'component':'models_and_strategies','jobs':a.jobs,'commands':commands}
except Exception as e:status={'passed':False,'proof_complete':False,'error':repr(e),'commands':commands};raise
finally:(rd/'status.json').write_text(json.dumps(status,indent=2)+'\n')
