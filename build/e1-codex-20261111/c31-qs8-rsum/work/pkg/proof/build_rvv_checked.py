#!/usr/bin/env python3
import argparse,concurrent.futures,hashlib,json,re,resource,shutil,subprocess,sys,time
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P)
a=argparse.ArgumentParser();a.add_argument('--vlen',type=int,required=True);a.add_argument('--jobs',type=int,default=8);a.add_argument('--support',required=True);a.add_argument('--strategy',required=True);a.add_argument('--unit',required=True);a.add_argument('--run-dir',required=True);args=a.parse_args()
D=Path(args.run_dir).resolve();D.mkdir(parents=True,exist_ok=False);S=Path(args.support).resolve();ST=Path(args.strategy).resolve();U=Path(args.unit).resolve();SRC=P/'proof/checked/rvv128';NS='RsumRvv'+str(args.vlen);records=[]
flags=json.loads((R/'.local/qcp/runtime/coq-flags.json').read_text())['flags']+['-Q',str(S/'neon'),'NeonLib','-Q',str(S/'rvv'),'VektoRvv','-Q',str(S/'spec'),'Qs8Rsum','-Q',str(ST),'RsumStrategies','-Q',str(D),NS]
def compile(file):
 cmd=['timeout',str(1200 if args.jobs==32 else 600),'prlimit','--as=34359738368','--',str(R/'.local/qcp/env-exec.sh'),*flags,str(D/file)]
 t=time.monotonic();r=subprocess.run(cmd,cwd=D,capture_output=True,text=True);(D/(file+'.log')).write_text(r.stdout+r.stderr);item=dict(file=file,command=cmd,rc=r.returncode,seconds=time.monotonic()-t);print(file,r.returncode,flush=True);return item
error=None;passed=False
try:
 shutil.copy2(U/'Types.v',D/'Types.v');shutil.copy2(U/'qcp/flat_goal.v',D/'flat_goal.v')
 actual=dict(re.findall(r'^Axiom (proof_of_\w+)\s*:\s*(\w+)\.',(D/'flat_goal.v').read_text(),re.M));owners={};files=[]
 for p in sorted(SRC.glob('*.v')):
  txt=p.read_text();code=re.sub(r'\(\*.*?\*\)','',txt,flags=re.S)
  assert not re.search(r'\b(?:Admitted|admit|Abort|Axiom|Parameter|Conjecture|timeout)\b|addr_of_arrow_field_inv',code),p
  txt=txt.replace('RsumRvv128',NS).replace('N := 32%Z','N := '+str(args.vlen//4)+'%Z').replace('M := 4%Z','M := '+str(args.vlen//32)+'%Z');(D/p.name).write_text(txt);files.append(p.name)
  for n,g in re.findall(r'^Lemma (proof_of_\w+)\s*:\s*(\w+)\.',txt,re.M):
   assert n not in owners,n;assert actual.get(n)==g,(n,g);owners[n]=p.stem
 assert set(owners)==set(actual),dict(missing=sorted(set(actual)-set(owners)),extra=sorted(set(owners)-set(actual)))
 for f in ['Types.v','flat_goal.v']:
  records.append(compile(f));assert records[-1]['rc']==0,f
 with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs)as pool:
  for item in pool.map(compile,files):records.append(item)
 assert all(x['rc']==0 for x in records),'checked source compilation'
 text='From '+NS+' Require Import flat_goal '+ ' '.join(Path(f).stem for f in files)+'.\nFrom RsumStrategies Require Import rsum_strategy_proof.\nModule Checked <: flat_goal.VC_Correct.\nInclude rsum_strategy_proof.\n'
 for n in actual:text+=f'Definition {n} := {owners[n]}.{n}.\n'
 text+='End Checked.\n'
 for n in actual:text+='Print Assumptions Checked.'+n+'.\n'
 (D/'Final.v').write_text(text);records.append(compile('Final.v'));passed=records[-1]['rc']==0
except Exception as e:error=str(e);print(error,flush=True)
status=dict(command=[sys.executable,*sys.argv],jobs=args.jobs,records=records,error=error,total_fields=len(actual)if'actual'in globals()else 0,whole_rvv_body_verified=passed,whole_kernel_verified=False,partial=True,rc=3 if passed else 1,maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
(D/'status.json').write_text(json.dumps(status,indent=2)+'\n');sys.exit(status['rc'])
