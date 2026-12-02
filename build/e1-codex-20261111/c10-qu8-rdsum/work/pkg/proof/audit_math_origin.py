"""Audit the min/doz translation against actual XNNPACK text and approved R51.
Only redundant parentheses and the two LP64 unsigned 64-bit C spellings are identified.
"""
import argparse,concurrent.futures,hashlib,json,os,resource,subprocess,time
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,required=True);p.add_argument('--run-dir',required=True);a=p.parse_args();assert a.jobs==32
P=Path(__file__).resolve().parent;REPO=__import__('paths').REPO;R=Path(a.run_dir).resolve();R.mkdir(parents=True,exist_ok=False);records=[]
(R/'tmp').mkdir();child_env=dict(os.environ,TMPDIR=str(R/'tmp'))
M=REPO/'benchmark/XNNPACK/src/xnnpack/math.h';C=M.with_name('common.h');raw=M.read_text();src='#include <stddef.h>\n#include "'+str(C)+'"\n'
for name in ['min','doz']:
 start=raw.index('XNN_INLINE static size_t '+name+'(');end=raw.index('\n}',start)+2;src+=raw[start:end]+'\n'
src+='size_t audit_helper_entry(size_t a,size_t b){return min(a,b)+doz(a,b);}\n';(R/'actual.c').write_text(src)
def run(cmd,log,seconds=120):
 t=time.time()
 def limit():resource.setrlimit(resource.RLIMIT_AS,(16*1024**3,16*1024**3))
 try:
  x=subprocess.run(cmd,capture_output=True,text=True,timeout=seconds,preexec_fn=limit,env=child_env);rc=x.returncode
  if log.endswith('.ast.json'):
   out=x.stdout;(R/(log+'.stderr')).write_text(x.stderr)
  else:out=x.stdout+x.stderr
 except subprocess.TimeoutExpired:rc=124;out='PROCESS TIMEOUT'
 (R/log).write_text(out);return dict(command=cmd,env_overrides={'TMPDIR':str(R/'tmp'),'RVV_PTR_LOWER_REPO':str(REPO)},rc=rc,seconds=time.time()-t,log=log)
def step(cmd,log):
 row=run(cmd,log);records.append(row)
 (R/'status.json').write_text(json.dumps(dict(jobs=a.jobs,scope='actual min/doz source-to-shim audit only',whole_kernel_verified=False,partial=True,commands=records),indent=2)+'\n')
 if row['rc']:raise SystemExit(row['rc'])
step(['gcc','-E','-P','-CC','-I',str(M.parents[1]),str(R/'actual.c'),'-o',str(R/'actual.i')],'preprocess.log')
step(['python3',str(P.parent/'tools/rvv_ptr_lower/rvv_ptr_lower.py'),str(R/'actual.i'),'--isa','neon','--preprocessed','--entry','audit_helper_entry','--config',str(P.parent/'tools/rvv_ptr_lower/config-neon-xc.json'),'--out-dir',str(R/'lowered')],'lower.log')
meta=json.loads((R/'lowered/actual.lowering.json').read_text());assert meta['tool']=='rvv_ptr_lower 1.21.0';assert len(meta['rewrites'])==2 and all(x['rule']=='R51' for x in meta['rewrites'])
shim=R/'shim.c';shim.write_bytes((P/'c/NeonMath/math.c').read_bytes())
# clang's AST is used only to compare syntax after the approved transformation, not as proof of semantics.
inputs=[]
for name,body in [('actual_checked',R/'lowered/actual.normalized.c'),('shim_checked',shim)]:
 checked=R/(name+'.c')
 checked.write_text('#include "'+str(body)+'"\n_Static_assert(sizeof(void*)==8 && sizeof(size_t)==8 && sizeof(unsigned long)==8 && sizeof(unsigned long long)==8 && sizeof(unsigned int)==4, "LP64 audit ABI");\n')
 inputs.append(checked)
def ast(path):
 cmd=['clang','-std=c11','-fsyntax-only','-Xclang','-ast-dump=json',str(path)];row=run(cmd,path.stem+'.ast.json');return path,row
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:results=list(ex.map(ast,inputs))
records += [row for _,row in results]
assert all(row['rc']==0 for _,row in results)
def ctype(d):
 s=d.get('desugaredQualType',d.get('qualType',''))
 if s in ['unsigned long','unsigned long long']:return 'u64-LP64'
 return s
allowed={'CompoundStmt','ReturnStmt','ConditionalOperator','BinaryOperator','UnaryOperator','DeclRefExpr','ImplicitCastExpr','IntegerLiteral'}
def canon(n):
 if n['kind']=='ParenExpr':return canon(n['inner'][0])
 assert n['kind'] in allowed,n['kind']
 out={k:n[k] for k in ['kind','opcode','castKind','value'] if k in n}
 if 'type' in n:out['type']=ctype(n['type'])
 if 'referencedDecl' in n:out['ref']=n['referencedDecl']['name']
 out['inner']=[canon(x) for x in n.get('inner',[])];return out
def functions(path):
 tree=json.loads(path.read_text());found={}
 def visit(n):
  if n.get('kind')=='FunctionDecl' and n.get('name') in ['min','doz']:
   bodies=[x for x in n.get('inner',[]) if x.get('kind')=='CompoundStmt']
   if bodies:
    params=[x for x in n['inner'] if x.get('kind')=='ParmVarDecl'];assert len(params)==2 and all(ctype(x['type'])=='u64-LP64' for x in params)
    found[n['name']]=canon(bodies[0])
  for x in n.get('inner',[]):visit(x)
 visit(tree);assert set(found)=={'min','doz'};return found
actual=functions(R/'actual_checked.ast.json');model=functions(R/'shim_checked.ast.json');assert actual==model
(R/'syntax-comparison.json').write_text(json.dumps(dict(equal=True,identifications=['ParenExpr identity','unsigned long and unsigned long long under explicit LP64 64-bit ABI'],functions=actual),indent=2)+'\n')
pins={str(f):hashlib.sha256(f.read_bytes()).hexdigest() for f in [M,C,P/'preprocess/neon-preamble.h',P/'c/NeonMath/math.c',P.parent/'tools/rvv_ptr_lower/rvv_ptr_lower.py']}
(R/'pins.json').write_text(json.dumps(pins,indent=2)+'\n')
(R/'status.json').write_text(json.dumps(dict(jobs=a.jobs,rc=0,scope='actual min/doz source-to-shim syntax audit with approved R51 and explicit LP64 ABI',whole_kernel_verified=False,partial=False,commands=records),indent=2)+'\n')
print('min/doz: actual XNNPACK source -> approved R51 -> identical body AST (parentheses/LP64 type spelling only)')
