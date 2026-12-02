#!/usr/bin/env python3
"""Cold compile the selected NEON sources and assemble the actual full VC_Correct."""
import argparse,concurrent.futures as cf,hashlib,json,re,subprocess,time
from pathlib import Path
P=Path(__file__).resolve().parents[1]
a=argparse.ArgumentParser();a.add_argument('--jobs',type=int,default=32);a.add_argument('--support',required=True);a.add_argument('--strategies',required=True);a.add_argument('--unit',required=True);a.add_argument('--run-dir',required=True);args=a.parse_args();assert args.jobs==32
D=Path(args.run_dir).resolve();S=P/'proof/checked/neon';manifest=json.load(open(S/'manifest.json'))
cmd=['python3',str(P/'proof/build_neon_body.py'),'--jobs','32','--support',str(Path(args.support).resolve()),'--strategies',str(Path(args.strategies).resolve()),'--unit',str(Path(args.unit).resolve()),'--generated',str(Path(args.unit).resolve()/'qcp'),'--run-dir',str(D)]
r=subprocess.run(cmd,capture_output=True,text=True);(D/'base.log').write_text(r.stdout+r.stderr)
if r.returncode:raise SystemExit(r.returncode)
base=json.load(open(D/'status.json'));prefix=base['records'][0]['command'][:-1];prefix[1]='300';prefix.insert(1,'--kill-after=5s')
actual=dict(re.findall(r'^Axiom (proof_of_\w+)\s*:\s*(\w+)\.',(D/'flat_goal.v').read_text(),re.M));assert set(actual)==set(manifest['candidates'])
files={};owners={}
for name,e in manifest['candidates'].items():
 assert actual[name]==e['goal'];f=S/e['file'];text=f.read_text();assert hashlib.sha256(f.read_bytes()).hexdigest()==e['sha256']
 code=re.sub(r'\(\*.*?\*\)','',text,flags=re.S)
 assert not re.search(r'\b(Admitted|admit|Abort|Axiom|Parameter|Conjecture|timeout)\b|addr_of_arrow_field_inv',code),f
 out='checked_'+f.name;files[out]=text;owners[name]=Path(out).stem
for f,text in files.items():(D/f).write_text(text)
def run(f):
 cmd=prefix+[f];t=time.monotonic();r=subprocess.run(cmd,cwd=D,capture_output=True,text=True);(D/(f+'.log')).write_text(r.stdout+r.stderr);print(f,r.returncode,flush=True);return dict(file=f,command=cmd,rc=r.returncode,seconds=time.monotonic()-t)
with cf.ThreadPoolExecutor(max_workers=args.jobs)as ex:records=list(ex.map(run,sorted(files)))
passed=all(r['rc']==0 for r in records)
if passed:
 text='From RdsumNeon Require Import flat_goal '+ ' '.join(Path(f).stem for f in sorted(files))+'.\nFrom RdsumStrategies Require Import rdsum_strategy_proof.\nModule Checked <: flat_goal.VC_Correct.\nInclude rdsum_strategy_proof.\n'
 for name in actual:text+=f'Definition {name} := {owners[name]}.{name}.\n'
 text+='End Checked.\n'
 for name in actual:text+=f'Print Assumptions Checked.{name}.\n'
 (D/'Final.v').write_text(text);records.append(run('Final.v'));passed=records[-1]['rc']==0
st=dict(passed=passed,whole_neon_body_verified=passed,whole_kernel_verified=False,partial=True,jobs=args.jobs,total_fields=len(actual),source_files=len(files),base_records=base['records'],records=records)
(D/'status.json').write_text(json.dumps(st,indent=2)+'\n');raise SystemExit(0 if passed else 1)
