from environment import repo_root
"""Audit fresh proof logs, resolving abbreviated Coq names before allowlisting."""
import pathlib,re,json,subprocess
P=pathlib.Path(__file__).resolve().parents[1]
R=repo_root(P)
def run(rd,coq,allowfile):
 rd=pathlib.Path(rd).resolve();coq=pathlib.Path(coq).resolve()
 names=set();blocks=0;files=[]
 for p in sorted(rd.rglob('*.log')):
  if p.name.startswith('Locate'):continue
  text=p.read_text(errors='replace');n=text.count('Axioms:')+text.count('Closed under the global context')
  if not n:continue
  files.append(str(p.relative_to(rd)));blocks+=n
  active=False
  for line in text.splitlines():
   if line=='Axioms:':active=True;continue
   if line.startswith('File "') or line=='Warning:' or line.startswith('Closed under the global context'):
    active=False;continue
   if active:
    match=re.match(r'^([A-Za-z_][A-Za-z0-9_.]*)\s*:',line)
    if match:names.add(match[1])
 allow={s.split('#')[0].strip().split()[0] for s in pathlib.Path(allowfile).read_text().splitlines() if s.split('#')[0].strip()}
 short=sorted(n for n in names if '.' not in n);mapping={}
 if short:
  text='From Coq Require Import ZArith List Lia String.\nFrom SimpleC.SL Require Import Mem SeparationLogic.\nImport Snaive_C_Rules64.\n'
  for n in short:text+='Goal True. idtac "RESOLVE '+n+'". exact I. Qed.\nLocate '+n+'.\n'
  p=rd/'LocateAudit.v';p.write_text(text)
  flags=json.loads((R/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
  cmd=['prlimit','--as=17179869184:17179869184','--','timeout','300',str(R/'.local/qcp/env-exec.sh'),*flags,str(p)]
  q=subprocess.run(cmd,cwd=rd,capture_output=True,timeout=330);(rd/'LocateAudit.log').write_bytes(q.stdout+q.stderr);assert q.returncode==0
  out=q.stdout.decode()
  for n in short:
   part=out.split('RESOLVE '+n+'\n',1)[1].split('RESOLVE ',1)[0]
   value=re.search(r'^Constant ([A-Za-z0-9_.]+)',part,re.M).group(1)
   mapping[n]=value.removeprefix('SimpleC.SL.')
 canonical={mapping.get(n,n.removeprefix('SimpleC.SL.')) for n in names}
 proof_logs=[p for p in rd.rglob('*.log') if 'Proofs' in p.parts]
 assert len(proof_logs)==2235+169+9+24+24,len(proof_logs)
 for p in proof_logs:
  t=p.read_text();assert 'Axioms:' in t or 'Closed under the global context' in t,p
 assert blocks>=len(proof_logs),blocks
 assert canonical<=allow,canonical-allow
 result={'required_field_logs':len(proof_logs),'blocks':blocks,'files':files,'raw_names':sorted(names),'resolution':mapping,'canonical_names':sorted(canonical),'all_STANDARD':True}
 (rd/'assumption-audit.json').write_text(json.dumps(result,indent=2));return result
