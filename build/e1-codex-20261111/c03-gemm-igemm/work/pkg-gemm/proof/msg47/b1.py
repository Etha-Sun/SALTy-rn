"""Replay the pinned B1 scanner on the three immutable supervisor raw goals."""
from pathlib import Path
import argparse,json,hashlib,importlib.util,sys,time
P=Path(__file__).resolve().parents[2];B=P/'proof/reuse-rvv-gemm/msg46-native';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
a=argparse.ArgumentParser();a.add_argument('--jobs',type=int,default=8,choices=[8,32]);a.add_argument('--run-dir',type=Path,required=True);a=a.parse_args();D=a.run_dir.resolve();D.mkdir(parents=True,exist_ok=False)
scanner=Path(__file__).resolve().parent/'tools/scan_goal.py';pins=json.load(open(scanner.parent/'pins.json'));assert sha(scanner)==pins['scan_goal.py'];spec=importlib.util.spec_from_file_location('pinned_b1',scanner);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
M=json.load(open(B/'manifest.json'));S=dict(argv=[sys.executable,*sys.argv],jobs=a.jobs,partial=True,formal_complete=False,rc=1,attempt_finished=False,scanner_sha256=sha(scanner),limits='Textual normalized addresses for points-to and UndefStructPred only; arrays/user predicates not examined.',results={});start=time.monotonic()
for v,g in M['generations'].items():
 p=B/g['goal_source'];assert sha(p)==g['goal_sha256'];n,b,at=m.scan_file(p);S['results'][v]=dict(goal_sha256=sha(p),definitions=n,lhs_atoms=at,duplicate_lhs_count=len(b),findings=b)
S['additional_results']={}
A=P/'proof/reuse-neon';am=json.load(open(A/'manifest.json'));extras={'A':A/am['current_generation']['goal_source']}
public=P/'proof/msg47/public/manifest.json'
if public.exists():
 pm=json.load(open(public));extras.update({'public:'+n:P/'proof/msg47/public'/u['raw_goal']for n,u in pm['units'].items()})
for label,p in extras.items():
 n,b,at=m.scan_file(p);S['additional_results'][label]=dict(goal_sha256=sha(p),definitions=n,lhs_atoms=at,duplicate_lhs_count=len(b),findings=b)
S.update(b1_checked=all(not e['duplicate_lhs_count']for e in [*S['results'].values(),*S['additional_results'].values()]),attempt_finished=True,seconds=time.monotonic()-start);S['rc']=3 if S['b1_checked']else 1;(D/'status.json').write_text(json.dumps(S,indent=2)+'\n');print({v:x['duplicate_lhs_count']for v,x in S['results'].items()});sys.exit(S['rc'])
