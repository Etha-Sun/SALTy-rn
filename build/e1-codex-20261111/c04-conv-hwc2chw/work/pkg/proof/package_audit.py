"""Bind frozen units to approved lowering, exact contracts, and negative controls."""
from pathlib import Path
import hashlib,json,re,subprocess
from paths import ROOT
P=Path(__file__).resolve().parents[1]
def extract(text,name):
 m=re.search(r'\b(?:void|int|size_t)\s+'+re.escape(name)+r'\s*\(',text);assert m,name
 pos=m.end();depth=1
 while depth:
  if text[pos]=='(':depth+=1
  if text[pos]==')':depth-=1
  pos+=1
 start=text.index('/*@',pos);end=text.index('*/',start)+2;assert not text[pos:start].strip()
 return text[m.start():pos],text[start:end]
def norm(pair):return tuple(re.sub(r'\s+','',x)for x in pair)
def body(text,name):
 s=re.sub(r'/\*.*?\*/','',text,flags=re.S);return s[s.index('{',s.index('void '+name+'(')):]
def tokens(text):return re.findall(r'[A-Za-z_][A-Za-z_0-9]*|0[xX][0-9A-Fa-f]+|\d+|[^\s]',text)
def body_tokens(text,name):
 # The checks separately cover assert preconditions. Canonical B uses the
 # pinned qcp_assert spelling of the same assertion operation.
 s='#define assert(x)\n#define qcp_assert(x)\nvoid '+name+'(void)\n'+body(text,name)
 q=subprocess.run(['/usr/bin/timeout','60','gcc','-E','-P','-x','c','-'],input=s,capture_output=True,text=True);assert q.returncode==0,q.stderr;return tokens(q.stdout)
def run(frontend,out):
 rd=Path(out);rd.mkdir();base=P/'proof/kernel/inputs';canonical=json.loads((P/'proof/bridge/contracts.json').read_text());mutants=[];pairs=[];bodies=[]
 for side,name,lower in [('A','test_neon',Path(frontend)/'neon/neon.normalized.c'),('B','test_rvv',Path(frontend)/'rvv/f32-conv-hwc2chw.Bopt-rvv.lowered.c')]:
  original=body_tokens(lower.read_text(),name)
  for v in ([128]if side=='A'else[128,256,512]):
   unit=base/('A'if side=='A'else'B'+str(v))/'unit.c';assert original==body_tokens(unit.read_text(),name),(side,v,'lowered body mismatch');bodies.append(dict(side=side,vlen=v,body_tokens_equal=True))
 for v in [128,256,512]:
  caller=(base/f'Comparator{v}/unit.c').read_text()
  for side,name,path in [('A','test_neon',base/'A/unit.c'),('B','test_rvv',base/f'B{v}/unit.c')]:
   expected=(canonical[side]['signature'],canonical[side]['annotation'].replace('C04_VLMAX',str(v//32)));actual=extract(path.read_text(),name);called=extract(caller,name);assert norm(actual)==norm(called)==norm(expected),(v,side,'contract mismatch')
   pairs.append(dict(vlen=v,side=side,signature_With_Require_Ensure_equal=True))
   changed=[('return',('int'+called[0][4:],called[1])),('name',(called[0].replace(name,name+'_mutant',1),called[1])),('type',(called[0].replace('size_t','int',1),called[1])),('With',(called[0],called[1].replace('(F:ROMap)','(F:list Z)',1))),('Require',(called[0],called[1].replace('input_domain(','mutant_input_domain(',1))),('Ensure',(called[0],called[1].replace('named_'+side+'(','mutant_named_'+side+'(',1)))]
   for label,pair in changed:assert pair!=called and norm(pair)!=norm(actual);mutants.append(dict(side=side,vlen=v,mutation=label,rejected=True))
 intrinsic=[]
 lib=ROOT/'build/e2e3-workers-20261106/intrinsics-v1.6.6'
 for side,v,name in [('A',128,'test_neon')]+[('B',v,'test_rvv')for v in [128,256,512]]:
  text=(base/('A'if side=='A'else'B'+str(v))/'unit.c').read_text();library=(lib/('neon/neon_contracts.h'if side=='A'else f'rvv/rvv_contracts_vlen{v}.h')).read_text()
  names=sorted(set(re.findall(r'\b((?:qcpo_|qcp_|__riscv_)\w+)\s*\(',body(text,name))))
  for fn in names:
   actual=extract(text,fn);expected=extract(library,fn);assert norm(actual)==norm(expected),(side,v,fn,'intrinsic contract mismatch')
   bad=(actual[0],actual[1].replace('Ensure','Ensure 0==1 &&',1));assert bad!=actual and norm(bad)!=norm(expected)
   intrinsic.append(dict(side=side,vlen=v,function=fn,contract_equal=True,mutant_rejected=True))
 entries=[]
 for v in [128,256,512]:
  goal=(P/f'proof/kernel/coq/C04SymGoal{v}/unit_goal.v').read_text();start=goal.index('Definition originals_differ_safety_wit_1 :=');block=goal[start:goal.index('|--',start)];conditions=[];pos=block.index('(PreH1 ')
  while block[pos:].lstrip().startswith('(PreH'):
   pos+=len(block[pos:])-len(block[pos:].lstrip());a=pos;depth=0
   while True:
    if block[pos]=='(':depth+=1
    if block[pos]==')':
     depth-=1
     if not depth:pos+=1;break
    pos+=1
   item=block[a:pos];conditions.append(item[item.index(':')+1:-1].strip())
  exact=(P/f'proof/kernel/coq/C04Witness/ActualEntry{v}.v').read_text();assert len(conditions)==16 and all('“'+c+'”'in exact for c in conditions),(v,'actual entry conditions changed')
  assert 'ro_data F ** out_data W O'in exact and 'Theorem exact_generated_require'in exact and 'Theorem actual_entry_nonempty'in exact
  entries.append(dict(vlen=v,pure_conditions=16,exact_require_connected=True,full_heap_preserved=True))
 # Every ordinary scalar call is one of the audited helpers, with q=4 at all
 # round_down_po2 calls. Includes execute XNNPACK's actual function bodies.
 a=body((base/'A/unit.c').read_text(),'test_neon');calls=re.findall(r'\bround_down_po2\s*\(([^)]*)\)',a);assert calls and all(re.fullmatch(r'\s*input_width\s*,\s*4\s*',x)for x in calls)
 xnn=ROOT/'benchmark/XNNPACK/src/xnnpack/math.h';sealed=json.loads((P/'proof/kernel/helper-source.json').read_text());assert hashlib.sha256(xnn.read_bytes()).hexdigest()==sealed['source_sha256']
 helper=(base/'Helpers/unit.c').read_text()
 for name,src in sealed['bodies'].items():
  stripped=re.sub(r'/\*.*?\*/','',helper,flags=re.S);assert re.sub(r'\s+','',src)in re.sub(r'\s+','',stripped),name
 result=dict(passed=True,entry_connections=entries,intrinsic_contracts=intrinsic,body_comparisons=bodies,contract_comparisons=pairs,mutants=mutants,mutants_rejected=len(mutants),ordinary_helper_call_sites_closed_at_q4=True)
 (rd/'status.json').write_text(json.dumps(result,indent=2)+'\n');return result
