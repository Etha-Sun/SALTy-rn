from pathlib import Path
import json,re,shutil,subprocess,hashlib,argparse
parser=argparse.ArgumentParser(description='Read-only round ghost/C callgraph audit; not proof.')
parser.add_argument('--build',required=True)
parser.add_argument('--name',required=True)
args=parser.parse_args()
if not all(re.fullmatch(r'[A-Za-z0-9_-]+',x) for x in [args.name,args.build]):raise ValueError('Unsafe name')
h=Path(__file__).resolve().parent
s=h/'.build'/args.build/'annotated'
assert {p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in s.iterdir() if p.is_file()}==json.loads((h/'input-lock.json').read_text())['annotated_sha256']
out=h/args.name
out.mkdir(exist_ok=False)
target=out/'c-with-ghost'
shutil.copytree(s,target)
for p in target.iterdir():
    if p.suffix not in {'.h','.c'}:continue
    t=p.read_text()
    t=re.sub(r'/\*@\s*ghost\b(.*?)\*/',lambda m:re.sub(r'/@.*?@/',' ',m[1],flags=re.S),t,flags=re.S)
    t=re.sub(r'/\*@.*?\*/',' ',t,flags=re.S)
    t=re.sub(r'//@\s*ghost\s*','',t)
    t=re.sub(r'//@[^\n]*','',t)
    p.write_text(t)
cmd=['clang-14','-std=c11','-Xclang','-ast-dump=json','-fsyntax-only','unit.c']
r=subprocess.run(cmd,cwd=target,text=True,capture_output=True,timeout=60)
(out/'clang.stderr').write_text(r.stderr)
if r.returncode:raise RuntimeError(r.stderr[-4000:])
ast=json.loads(r.stdout)
def nodes(n):
    yield n
    for x in n.get('inner',[]):yield from nodes(x)
functions={}
unresolved_calls={}
for n in nodes(ast):
    if n.get('kind')!='FunctionDecl':continue
    body=next((x for x in n.get('inner',[]) if x.get('kind')=='CompoundStmt'),None)
    if body is None:continue
    calls=set()
    unresolved=0
    for x in nodes(body):
        if x.get('kind')=='CallExpr':
            decl=next((y.get('referencedDecl',{}) for y in nodes(x.get('inner',[{}])[0]) if y.get('kind')=='DeclRefExpr'),{})
            if decl.get('kind')=='FunctionDecl':calls.add(decl['name'])
            else:unresolved+=1
    functions[n['name']]=sorted(calls)
    if unresolved:unresolved_calls[n['name']]=unresolved
reachable=set()
stack=['equivalent']
while stack:
    f=stack.pop()
    if f in reachable:continue
    reachable.add(f)
    stack+=functions.get(f,[])
selected=reachable & set(functions)-{'test_neon','test_rvv'}
inline={'test_neon','test_rvv'}
bodyreach=reachable & set(functions)
report={'source_sha256':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in s.iterdir() if p.is_file()},'method':'Clang AST of diagnostic copy with ghost C materialized and ACSL predicates/contracts stripped; ordinary and ghost direct C calls only, not proof evidence.','command':cmd,'callgraph':functions,'unresolved_calls':unresolved_calls,'reachable_from_equivalent':sorted(reachable),'reachable_defined_functions':sorted(bodyreach),'inlined_functions':sorted(inline),'selected_functions':sorted(selected),'missing_reachable_defined_bodies':sorted(bodyreach-selected-inline),'trusted_external_calls':sorted(reachable-set(functions)),'extra_selected_body_functions':sorted(selected-bodyreach),'qualification':'Inlining test_neon/test_rvv is part of exact WP command. Every remaining reachable defined body must occur in selected WP scope. ACSL-only logical symbols are checked separately by global lemma scope or the pinned model, not by this C callgraph.'}
(out/'review.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in {'source_sha256','callgraph','selected_functions'}},indent=2))
