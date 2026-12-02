"""Fresh explicit points-to duplicate scan; array intervals are reported separately."""
import pathlib,importlib.util,json,re,collections
def norm(s):return re.sub(r"\s+"," ",s).replace("( ","(").replace(" )",")").strip()
P=pathlib.Path(__file__).resolve().parents[1]
def term(s,i=0):
 while i<len(s)and s[i].isspace():i+=1
 a=i;depth=0
 while i<len(s):
  c=s[i]
  if c=='(':depth+=1
  elif c==')':
   if depth==0:break
   depth-=1
  elif c.isspace()and depth==0:break
  i+=1
 return norm(s[a:i]),i

def lefts(body):
 cur=[];active=True
 for l in body:
  if l.lstrip().startswith('forall '):cur=[];active=True;continue
  if '|--' in l:
   yield cur;cur=[];active=False
  elif active:cur.append(l.strip())
def array_scan(path):
 spec=importlib.util.spec_from_file_location("scan_goal_atoms",P/"proof/lib/scan_goal.py");scanner=importlib.util.module_from_spec(spec);spec.loader.exec_module(scanner)
 counts=collections.Counter();bad=[];name=None;body=[]
 def finish():
  if name is None:return
  for block in lefts(body):
   bases=[];rds=[]
   for line in block:
    line=re.sub(r'^\*\*\s*','',line).strip()
    ma=re.match(r'\((\w+Array)\.(full|undef_full|missing_i)\s+',line)
    if ma:
     base,j=term(line,ma.end());length,j=term(line,j)
     counts[ma[1]+'.'+ma[2]]+=1
     if ma[2]!='missing_i':bases.append(base)
    if line.startswith('(rd_mem '):rds.append(line)
   duplicate=[b for b,n in collections.Counter(bases).items() if n>1]
   canonical=lambda t:re.sub(r'[()\s]','',t)
   points=[canonical(a) for kind,a,_,_ in scanner.atoms_of(block) if kind=='pt']
   duplicate += [b for b in bases if canonical(b) in points]
   if duplicate or len(rds)>1:bad.append({'goal':name,'duplicate_array_bases':duplicate,'rd_mem_count':len(rds)})
 with pathlib.Path(path).open() as f:
  for line in f:
   if line.startswith('Definition '):
    finish();ma=re.match(r'Definition (\w+) :=',line);name=ma[1]if ma else None;body=[]
   elif name is not None:
    if line.rstrip() == '.':finish();name=None;body=[]
    else:body.append(line)
 finish();return dict(counts),bad

def run(rd,goals):
 spec=importlib.util.spec_from_file_location('scan_goal',P/'proof/lib/scan_goal.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
 records=[]
 for path in goals:
  path=pathlib.Path(path);n,bad,atoms=m.scan_file(str(path),None);assert not bad,(path,bad)
  counts,collisions=array_scan(path);assert not collisions,(path,collisions)
  records.append({'file':str(path),'sequents':n,'LHS_points':atoms,'duplicate_addresses':0,'array_predicates':counts,'duplicate_array_bases':0,'duplicate_RDMap_footprints':0})
 # These fixtures exercise the same parser used above.
 fixture=pathlib.Path(rd)/'negative-array.v';fixture.parent.mkdir(parents=True,exist_ok=True)
 for body in ['(CharArray.full p n L)\n **(CharArray.full p n L)', '(rd_mem M)\n **(rd_mem M)']:
  fixture.write_text('Definition mutant :=\nforall p n L M,\n'+body+'\n|-- emp\n.\n')
  _,bad=array_scan(fixture);assert bad,'B1 duplicate mutation accepted'
 result={'negative_mutations_rejected':2,'explicit_points_scan_passed':True,'array_base_scan_passed':True,'interval_argument':'proof/B1-AUDIT.zh-CN.md and checked IntervalFacts.v','semantic_interval_audit':'manual, with checked segment lemmas','records':records}
 rd=pathlib.Path(rd);rd.mkdir(exist_ok=True);(rd/'status.json').write_text(json.dumps(result,indent=2));return result
