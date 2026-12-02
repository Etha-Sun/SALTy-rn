#!/usr/bin/env python3
"""Compile concrete proof sources and instantiate the exact generated VC interface."""
import argparse,concurrent.futures,json,re,subprocess,sys,time
from pathlib import Path
from environment import PKG,ROOT,ENV
p=argparse.ArgumentParser();p.add_argument('--deps',type=Path,required=True);p.add_argument('--unit',type=Path,required=True);p.add_argument('--side',choices=['neon','rvv','spec'],required=True);p.add_argument('--vlen',type=int,default=128);p.add_argument('--jobs',type=int,required=True);a=p.parse_args()
rd=a.deps.resolve();unit=a.unit.resolve();out=unit/'proofs';out.mkdir(exist_ok=False)
ns='C26Neon' if a.side=='neon' else 'C26'+('Rvv' if a.side=='rvv' else 'Spec')+str(a.vlen)
flags=json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
base=[]
for n in ['VektoRvv','NeonLib','C26','C26Strategies','C26NeonStrategies']:base+=['-Q',str(rd/n),n]
base+=['-Q',str(unit/'qcp'),ns,'-Q',str(out),ns+'Proofs']
if a.side!='spec':base+=['-Q',str(unit/'layout'),'C26NeonLayout' if a.side=='neon' else 'C26Layout'+str(a.vlen)]
goal=(unit/'qcp/flat_goal.v').read_text();stub=(unit/'qcp/flat_proof_auto.v').read_text();preamble=stub[:stub.index('Lemma ')]
manual='rvv' if a.side=='rvv' else a.side+'-final';d=PKG/'proof/manual'/manual
names=re.findall(r'^Axiom proof_of_(\w+)\s*:',goal,re.M);assert names and len(set(names))==len(names)
allowed={s.split('#')[0].strip() for s in (ROOT/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if s.split('#')[0].strip()}
def run(label,file):
 argv=['timeout','900','prlimit','--as=34359738368','--',str(ENV),*flags,*base,str(file)]
 t=time.time();r=subprocess.run(argv,capture_output=True,text=True);(out/(label+'.log')).write_text(r.stdout+r.stderr)
 return dict(label=label,argv=argv,rc=r.returncode,seconds=time.time()-t)
def one(item):
 i,n=item;src=d/(n+'.v.inc');assert src.exists(),src
 body=src.read_text()
 if a.side=='rvv':body=re.sub(r'\b16\b',str(a.vlen//8),body)
 extra='\nFrom C26 Require Import RvvLane KernelModel Memory NeonLists Observation SpecMemory.\n'
 extra+='From VektoRvv Require Import RvvModel.\n'
 helper=(PKG/'proof/rvv_helpers.v.inc').read_text()
 text=preamble+extra+helper+body
 assert not re.search(r'\b(?:Admitted|Axiom|Parameter|admit|timeout)\b',text),src
 f=out/f'VC{i:03}.v';f.write_text(text);r=run(f'VC{i:03}',f);r['name']=n;return r
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:results=list(pool.map(one,enumerate(names)))
status=dict(argv=sys.argv,jobs=a.jobs,partial=True,whole_kernel_verified=False,rc=3,commands=results,total=len(names),proved=sum(r['rc']==0 for r in results))
try:
 assert status['proved']==len(names),'Some obligations failed.'
 text='From '+ns+' Require Import flat_goal.\nFrom C26Strategies Require Import c26_array_strategy_proof c26_compare_array_strategy_proof.\n'
 if a.side=='neon':text+='From C26NeonStrategies Require Import neon_array_strategy_proof.\n'
 text+='From '+ns+'Proofs Require '+' '.join(f'VC{i:03}' for i in range(len(names)))+'.\nModule Verified : VC_Correct.\nInclude c26_array_strategy_proof.\n'
 if a.side=='neon':text+='Include neon_array_strategy_proof.\n'
 if a.side=='spec':text+='Include CheckedComparatorStrategies.\n'
 for i,n in enumerate(names):text+=f'Definition proof_of_{n} := VC{i:03}.proof_of_{n}.\n'
 text+='End Verified.\n'
 for n in names:text+='Print Assumptions Verified.proof_of_'+n+'.\n'
 f=out/'Verified.v';f.write_text(text);r=run('Verified',f);results.append(r);assert r['rc']==0
 audit=(out/'Verified.log').read_text();assumptions=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',audit,re.M))-{'Axioms'}
 assert not assumptions-allowed,sorted(assumptions-allowed)
 assert audit.count('Axioms:')+audit.count('Closed under the global context')==len(names)
 status.update(rc=0,partial=False,body_verified=True,assumptions=sorted(assumptions))
except Exception as e:status['error']=str(e)
(out/'status.json').write_text(json.dumps(status,indent=2)+'\n')
print(a.side,a.vlen,status['proved'],status['total'],'rc',status['rc']);sys.exit(status['rc'])
