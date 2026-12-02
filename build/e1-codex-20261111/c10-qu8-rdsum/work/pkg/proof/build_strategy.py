import argparse,concurrent.futures,json,resource,shutil,subprocess,time
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,default=32);p.add_argument('--run-dir',required=True);a=p.parse_args();assert a.jobs==32
PKG=Path(__file__).resolve().parents[1];WORK=PKG.parent;REPO=__import__('paths').REPO;RUN=Path(a.run_dir).resolve();RUN.mkdir(parents=True,exist_ok=False);CORE=RUN/'Core';STRAT=RUN/'Strategy';CORE.mkdir();STRAT.mkdir()
for f in (PKG/'proof/coq/Core').glob('*.v'):shutil.copy2(f,CORE/f.name)
for f in ('window.strategies','window_def.h'):shutil.copy2(PKG/'proof/c/MemoryWindow'/f,STRAT/f)
ENV=REPO/'.local/qcp/env-exec.sh';FLAGS=json.loads((REPO/'.local/qcp/runtime/coq-flags.json').read_text())['flags']+['-Q',str(CORE),'Qu8Rdsum','-Q',str(STRAT),'MemWindow'];records=[]
def run(cmd,cwd,log):
 t=time.time()
 def limit():resource.setrlimit(resource.RLIMIT_AS,(32*1024**3,32*1024**3))
 r=subprocess.run(cmd,cwd=cwd,capture_output=True,text=True,timeout=600,preexec_fn=limit);(RUN/log).write_text(r.stdout+r.stderr);records.append(dict(command=cmd,cwd=str(cwd),rc=r.returncode,seconds=time.time()-t));(RUN/'status.json').write_text(json.dumps(dict(jobs=a.jobs,whole_kernel_verified=False,commands=records),indent=2)+'\n');print(log,r.returncode,flush=True)
 if r.returncode:raise SystemExit(r.returncode)
def coq(file):run([str(ENV),*FLAGS,str(file)],RUN,file.stem+'.log')
run([str(ENV),'StrategyCheck','--arch=64','--endian=little','--input-file='+str(STRAT/'window.strategies'),'--coq-output-dir='+str(STRAT),'--coq-logic-path=MemWindow','-slp',str(STRAT),'MemWindow'],RUN,'StrategyCheck.log')
shutil.copy2(PKG/'proof/c/MemoryWindow/window_strategy_proof.v',STRAT/'window_strategy_proof.v')
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:list(ex.map(coq,[CORE/'Model.v']))
for f in ('MemoryModel.v','ArrayWindow.v'):coq(CORE/f)
for f in ('window_strategy_goal.v','window_strategy_proof.v','window_strategy_goal_check.v'):coq(STRAT/f)
# A real unified-library load from rd_mem, followed by restoring the unchanged map.
PROBE=RUN/'Probe';PROBE.mkdir();RVV=RUN/'Rvv';RVV.mkdir();LAYOUT=RUN/'Layout';LAYOUT.mkdir()
LIB=REPO/'build/e2e3-workers-20261106/intrinsics-v1.6.4'
shutil.copy2(LIB/'rvv/RvvModel.v',RVV/'RvvModel.v');shutil.copy2(PKG/'proof/coq/Layout128/Layout.v',LAYOUT/'Layout.v')
FLAGS+=['-Q',str(RVV),'VektoRvv','-Q',str(LAYOUT),'Layout128','-Q',str(PROBE),'WindowProbe']
s=(PKG/'proof/c/MemoryWindow/probe.c').read_text().replace('@WINDOW_STRATEGIES@',str(STRAT/'window.strategies'));(PROBE/'probe.c').write_text(s)
run([str(ENV),'qcp','--arch=64','--endian=little','--no-exec-info','--no-strategy-gen','--input-file='+str(PROBE/'probe.c'),'--coq-output-dir='+str(PROBE),'--coq-logic-path=WindowProbe','-slp',str(STRAT),'MemWindow'],RUN,'probe-qcp.log')
shutil.copy2(PKG/'proof/coq/MemoryProbe/probe_proof_auto.v',PROBE/'probe_proof_auto.v')
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:list(ex.map(coq,[RVV/'RvvModel.v',LAYOUT/'Layout.v']))
for f in ('probe_goal.v','probe_proof_auto.v','probe_proof_manual.v','probe_goal_check.v'):coq(PROBE/f)
(PROBE/'Assumptions.v').write_text('From WindowProbe Require Import probe_goal_check.\nFrom MemWindow Require Import window_strategy_proof.\nPrint Assumptions VC_Correctness.proof_of_borrow_return_wit_1.\nPrint Assumptions VC_Correctness.proof_of_borrow_partial_solve_wit_1_pure.\nPrint Assumptions VC_Correctness.proof_of_borrow_partial_solve_wit_1.\nPrint Assumptions MemWindow.window_strategy_proof.window_strategy1_correctness.\nPrint Assumptions MemWindow.window_strategy_proof.window_strategy2_correctness.\n')
coq(PROBE/'Assumptions.v')
