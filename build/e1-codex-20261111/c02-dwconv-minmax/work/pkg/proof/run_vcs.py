#!/usr/bin/env python3
"""Incremental VC diagnostic runner. A failed/partial attempt never issues rc=0."""
import argparse,pathlib,json,subprocess,time,concurrent.futures,re,shutil
p=argparse.ArgumentParser();p.add_argument('--build',required=True);p.add_argument('--run-dir',required=True);p.add_argument('--jobs',type=int,default=32);p.add_argument('--sample',action='store_true');p.add_argument('--failed-from');p.add_argument('--names',nargs='*');p.add_argument('--isa',nargs='*',default=['neon','rvv128','rvv256','rvv512']);a=p.parse_args()
P=pathlib.Path(__file__).resolve().parents[1];R=P.parents[4];rd=pathlib.Path(a.build).resolve();out=pathlib.Path(a.run_dir).resolve();out.mkdir(parents=True,exist_ok=True)
if any(out.iterdir()):raise SystemExit('empty run-dir required')
if a.jobs!=32:raise SystemExit('requires jobs32')
flags=json.loads((R/'.local/qcp/runtime/coq-flags.json').read_text())['flags'][2:]
items=[('Neon','neon'),('Rvv128','rvv128'),('Rvv256','rvv256'),('Rvv512','rvv512')];nsmap={isa:ns for ns,isa in items}
extra=sum((['-Q',str(rd/ns),ns]for ns in ['Dwconv','NeonLib','VektoRvv']),[])+sum((['-Q',str(rd/ns),'Dwconv'+ns]for ns,_ in items),[])
jobs=[];records=[]
failed=None
if a.failed_from:failed={(x["isa"],x["name"]) for x in json.loads(pathlib.Path(a.failed_from).read_text())["records"] if x["rc"]!=0}
for isa in a.isa:
 directory=out/isa;directory.mkdir();extra+=['-Q',str(directory),'VC'+nsmap[isa]]
 data=json.loads((P/'proof/profiles'/isa/'vcs/fields.json').read_text())
 for d in data:
  n=d['name']
  if failed is not None and (isa,n)not in failed:continue
  tail=n.removeprefix('test_neon_').removeprefix('test_rvv_')
  if a.names and tail not in a.names:continue
  if a.sample and not a.names and tail not in ['safety_wit_1','safety_wit_2','safety_wit_3','safety_wit_4','safety_wit_5','partial_solve_wit_1','partial_solve_wit_1_pure','partial_solve_wit_2','partial_solve_wit_2_pure','return_wit_1']:continue
  shutil.copyfile(P/'proof/profiles'/isa/'vcs'/d['file'],directory/d['file']);jobs.append((isa,d,directory))
def run(job):
 isa,d,directory=job;t=time.time();cmd=['prlimit','--as=17179869184','timeout','120',str(R/'.local/qcp/env-exec.sh'),'coqc',*flags,*extra,str(directory/d['file'])]
 source=(directory/d['file']).read_text()
 expected='proof_of_'+d['name']
 invalid=bool(re.search(r'\b(?:Admitted|Abort|admit)\b',source)) or ('Print Assumptions '+expected+'.') not in source or not re.search(r'\bQed\.',source)
 try:
  if invalid:rc=2;log=b'Rejected: candidate must contain Qed and Print Assumptions, without Abort/admit.\n'
  else:
   q=subprocess.run(cmd,capture_output=True,timeout=130);rc=q.returncode;log=q.stdout+q.stderr
 except subprocess.TimeoutExpired as e:rc=124;log=(e.stdout or b'')+(e.stderr or b'')
 if rc==0:
  allow=set()
  for line in (P/'proof/assumptions-allowlist.txt').read_text().splitlines():
   value=line.split('#')[0].strip()
   if value:allow.add(value)
  names=re.findall(r'^([A-Za-z_][\w.]*)(?=\s*:)',log.decode(errors='replace'),re.M)
  aliases={}
  for value in allow:aliases.setdefault(value.split('.')[-1],[]).append(value)
  unknown=[]
  for value in names:
   if value=='Axioms':continue
   if value in allow:continue
   if len(aliases.get(value,[]))==1:continue
   unknown.append(value)
  if unknown or b'addr_of_arrow_field_inv' in log:
   rc=2;log+=('\nRejected assumptions: '+repr(unknown)).encode()
 (directory/(d['file']+'.log')).write_bytes(log)
 record=dict(isa=isa,name=d['name'],file=d['file'],argv=cmd,rc=rc,seconds=time.time()-t)
 records.append(record)
 print(isa,d['name'],rc,flush=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:list(pool.map(run,jobs))
status=dict(argv=__import__('sys').argv,jobs=a.jobs,partial=True,passed=False,rc=3,total=len(records),closed=sum(x['rc']==0 for x in records),records=records)
(out/'status.json').write_text(json.dumps(status,indent=2)+'\n');print('closed',status['closed'],'/',status['total']);raise SystemExit(3)
