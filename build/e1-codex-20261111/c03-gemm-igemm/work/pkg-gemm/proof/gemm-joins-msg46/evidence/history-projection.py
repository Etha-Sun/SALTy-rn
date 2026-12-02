"""Definitional equality against fresh, unmodified QCP-translated conditions."""
from pathlib import Path
import re,json,hashlib,subprocess,time
D=Path('runs/msg46-history-equality02');D.mkdir(exist_ok=False)
raw=Path('runs/msg46-history-native02/goal/unit_goal.v').read_text();history=Path('runs/msg46-opaque-candidate02/History.v').read_text();rows=json.load(open('runs/msg46-history-native-sources02/mapping.json'));header=raw[:raw.index('(*----- Function')];defs=[];lemmas=[];bindings=[]
for row in rows:
 name=row['name'];native=row['native_function']+'_return_wit_1';block=raw.split('Definition '+native+' :=',1)[1].split('\n(*----- Function',1)[0].split('\nModule Type ',1)[0]
 conditions=[]
 for m in re.finditer(r'\(PreH\d+ : ',block):
  start=m.end();level=1;i=start
  while level:
   if block[i]=='(':level+=1
   elif block[i]==')':level-=1
   i+=1
  term=block[start:i-1]
  for x in row['pointers']+row['scalars']:term=re.sub(r'\b'+x+'_pre'+r'\b',x,term)
  conditions.append(term)
 assert len(conditions)==row['conditions'],(name,len(conditions),row['conditions'])
 decl=history.split('Definition '+name+' ',1)[1].split(' : Prop :=',1)[0]
 defs.append('Definition native_'+name+' '+decl+' : Prop :=\n exists ('+' '.join(row['tails'])+':list Z),\n '+' /\\\n '.join(conditions)+'.\n')
 lemmas.append('Lemma equal_'+name+' : @'+name+' = @native_'+name+'.\nProof. reflexivity. Qed.\nPrint Assumptions equal_'+name+'.\n')
 bindings.append(dict(name=name,native_definition=native,raw_sha256=hashlib.sha256(raw.encode()).hexdigest(),native_block_sha256=hashlib.sha256(block.encode()).hexdigest(),conditions=len(conditions)))
p=D/'HistoryEquality.v';p.write_text(header+'\n'.join(defs)+'\n'.join(lemmas))
cmd=json.load(open('runs/msg44-support01/status.json'))['base_argv']+['-Q',str(Path('runs/msg46-history-coq01').resolve()),'C03Msg46','-Q',str(D.resolve()),'C03Msg46Equality',str(p.resolve())]
t=time.monotonic();r=subprocess.run(cmd,capture_output=True,text=True,timeout=330);(D/'compile.log').write_text(r.stdout+r.stderr)
(D/'status.json').write_text(json.dumps(dict(argv=cmd,rc=r.returncode,seconds=time.monotonic()-t,bindings=bindings,checked=len(rows)if r.returncode==0 else 0,raw_modified=False,claim='Exact native pure-history translation only; no kernel field validity credit.'),indent=2)+'\n');print(r.returncode,r.stderr[-2200:])
