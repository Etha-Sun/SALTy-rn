import argparse,concurrent.futures,hashlib,json,os,re,resource,shutil,subprocess,time
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,required=True);p.add_argument('--run-dir',required=True);p.add_argument('--goals',required=True);p.add_argument('--vlen',type=int,default=128,choices=[128,256,512]);p.add_argument('--timeout',type=int,default=180);p.add_argument('--only');p.add_argument('--unit-name',default='neon',choices=['neon','bridge']);a=p.parse_args();assert a.jobs==32
from paths import REPO, LIB
P=Path(__file__).resolve().parent;R=Path(a.run_dir).resolve();R.mkdir(parents=True,exist_ok=False)
namespace=('Neon' if a.unit_name=='neon' else 'Bridge')+str(a.vlen)
goal_name=a.unit_name+'_goal'
Gsource=Path(a.goals).resolve();generation=json.loads((Gsource.parent/'status.json').read_text());assert generation['rc']==0,'Only complete QCP generation may establish the interface baseline'
assert generation['output_sha256'][Gsource.name]==hashlib.sha256(Gsource.read_bytes()).hexdigest(), 'generated goal drift'
if a.unit_name=='neon':
 inp=Path(next(x.split('=',1)[1] for x in generation['command'] if x.startswith('--input-file=')))
 assert hashlib.sha256(inp.read_bytes()).hexdigest()==generation['input_sha256']
 text=inp.read_text();body=text[text.index('void test_neon('):]
 tokens=re.findall(r'\w+|[^\s\w]',re.sub(r'/\*.*?\*/|//[^\n]*','',body,flags=re.S))
 pin=json.loads((P.parent/'ledger.json').read_text())['compatibility_rewrites'][0]['signed_function_tokens_sha256']
 assert hashlib.sha256(json.dumps(tokens,separators=(',',':')).encode()).hexdigest()==pin, 'original signed A body token binding'

dirs={n:R/n for n in ['Core','Rvv','NeonLib','Layout','NeonCore','NeonMath','Goals','Support','VCs','Manual','Reuse','CommonLib','tmp']}
for d in dirs.values():d.mkdir()
for f in (P/'coq/Core').glob('*.v'):shutil.copy2(f,dirs['Core']/f.name)
for name in ['CommonLib','FloorModel']:shutil.copy2(LIB/('common/'+name+'.v'),dirs['CommonLib']/(name+'.v'))
shutil.copy2(LIB/'neon/NeonLibFacts.v',dirs['NeonLib']/'NeonLibFacts.v')
for source,dest in [(LIB/'rvv/RvvModel.v',dirs['Rvv']/'RvvModel.v'),(LIB/'neon/NeonLib.v',dirs['NeonLib']/'NeonLib.v'),(P/'coq/LayoutNeon/Layout.v',dirs['Layout']/'Layout.v'),(P/'coq/NeonCore/Model.v',dirs['NeonCore']/'Model.v'),(P/'coq/NeonMath/Model.v',dirs['NeonMath']/'Model.v'),(P/'coq/BoptFacts.v',dirs['Support']/'BoptFacts.v'),(P/'coq/NeonFacts.v',dirs['Support']/'NeonFacts.v')]:shutil.copy2(source,dest)
shutil.copy2(P/'coq/NeonCountFacts.v',dirs['Support']/'NeonCountFacts.v')
for f in (P/('manual-'+a.unit_name)).glob('*.proof'):shutil.copy2(f,dirs['Manual']/f.name)
reuse_order=[]
if a.unit_name=='neon':
 reuse_order=json.loads((P/'coq/NeonReuse/sources.json').read_text())['compile_order']+['NeonVectorFacts']
 for name in reuse_order:
  source=P/'coq'/('NeonVectorFacts.v' if name=='NeonVectorFacts' else 'NeonReuse/'+name+'.v')
  shutil.copy2(source,dirs['Reuse']/(name+'.v'))
 shutil.copy2(P/'coq/NeonArrayFacts.v',dirs['Reuse']/'NeonArrayFacts.v')
 for name in ['BoptVectorFacts','BoptOutputFacts']:
  shutil.copy2(P/'coq'/(name+'.v'),dirs['Support']/(name+'.v'))

s=Gsource.read_text();(dirs['Goals']/(goal_name+'.v')).write_text(s)
helper=(P/'coq/NeonMath/Proof.v').read_text();(R/'helper-proof-source.v.txt').write_text(helper)
pins={str(f.relative_to(R)):hashlib.sha256(f.read_bytes()).hexdigest() for name,d in dirs.items() if name!='tmp' for f in d.iterdir() if f.is_file()}
pins['helper-proof-source.v.txt']=hashlib.sha256(helper.encode()).hexdigest();pins['builder-script']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
(R/'source-snapshot.json').write_text(json.dumps(pins,indent=2)+'\n')
flags=json.loads((REPO/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
for name,ns in [('Core','Qu8Rdsum'),('Rvv','VektoRvv'),('NeonLib','NeonLib'),('Layout','LayoutNeon'),('NeonCore','NeonCore'),('NeonMath','NeonMath'),('Goals',namespace),('Support','BoptVCs'),('VCs','NeonVCs'),('Reuse','NeonReuse'),('CommonLib','CommonLib')]:flags+=['-Q',str(dirs[name]),ns]
env=dict(os.environ,TMPDIR=str(dirs['tmp']));records=[]
def compile(f,seconds=600):
 cmd=['prlimit','--as=17179869184:17179869184','--',str(REPO/'.local/qcp/env-exec.sh'),*flags,str(f)];t=time.time();log=R/(f.parent.name+'-'+f.stem+'.log')
 with log.open('w') as stream:
  try:rc=subprocess.run(cmd,cwd=R,env=env,stdout=stream,stderr=subprocess.STDOUT,timeout=seconds).returncode
  except subprocess.TimeoutExpired:rc=124;stream.write('\nPROCESS TIMEOUT\n')
 return dict(file=str(f.relative_to(R)),command=cmd,env_overrides={'TMPDIR':str(dirs['tmp'])},rc=rc,seconds=time.time()-t,log=log.name)
def status(**kw):(R/'status.json').write_text(json.dumps(dict(jobs=a.jobs,whole_kernel_verified=False,scope='C-005 '+a.unit_name+' C-shim profile',vlen=a.vlen,commands=records,**kw),indent=2)+'\n')
C=dirs['Core'];groups=[[C/'Model.v',dirs['Rvv']/'RvvModel.v',dirs['NeonLib']/'NeonLib.v',dirs['Layout']/'Layout.v',dirs['NeonMath']/'Model.v',dirs['CommonLib']/'CommonLib.v',dirs['CommonLib']/'FloorModel.v'],[C/'MemoryModel.v',C/'ControlModel.v',C/'VectorModel.v',C/'IntegerFacts.v'],[C/'ArrayWindow.v',C/'ProgramModel.v'],[C/'BoptModel.v',C/'RowFacts.v'],[dirs['NeonCore']/'Model.v'],[dirs['Goals']/(goal_name+'.v')],[dirs['Support']/'BoptFacts.v'],[dirs['Support']/'NeonFacts.v'],[dirs['Support']/'NeonCountFacts.v']]
if reuse_order:
 at=next(i for i,g in enumerate(groups) if any(f.parent==dirs['Goals'] for f in g))
 groups[at:at]=[[dirs['Reuse']/(name+'.v')] for name in reuse_order]
groups.insert(1,[dirs['NeonLib']/'NeonLibFacts.v'])
if a.unit_name=='neon':
 groups += [[dirs['Support']/'BoptVectorFacts.v'],[dirs['Support']/'BoptOutputFacts.v'],[dirs['Reuse']/'NeonArrayFacts.v']]
for group in groups:
 with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:rs=list(ex.map(compile,group))
 records+=rs;status(partial=True)
 for row in rs:print(row['file'],row['rc'],flush=True)
 if any(x['rc'] for x in rs):raise SystemExit(1)
fields=re.findall(r'^Axiom proof_of_(\w+)\s*:',s,re.M);assert fields
header='''From Coq Require Import ZArith Lia List String.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonCore Require Import Model.
From NeonMath Require Import Model.
From NeonLib Require Import NeonLib.
From LayoutNeon Require Import Layout.
From @NS@ Require Import @GOAL@.
From BoptVCs Require Import NeonFacts NeonCountFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string_scope.
'''.replace('@NS@',namespace).replace('@GOAL@',goal_name)
if a.unit_name=='neon':
 header+='From NeonReuse Require Import NeonLaneStep NeonBatchFacts OuterPointerFacts NeonVectorFacts FastFrame NeonWindowFacts NeonArrayFacts.\n'
 vector_ops=re.findall(r'^Definition (n_v\w+)\b',(dirs['NeonLib']/'NeonLib.v').read_text(),re.M)
 header+='Local Opaque '+' '.join(vector_ops+['rd_mem','rd_read','rd_acc16','rd_acc32','rd_partial','UIntArray.full','UIntArray.undef_full','UIntArray.mixed_full','UShortArray.full','UShortArray.undef_full','UCharArray.full','UCharArray.undef_full'])+'.\n'

layouts=re.findall(r'^Definition (UndefStructPred\w+) ',(dirs['Layout']/'Layout.v').read_text(),re.M)
files=[]
for field in fields:
 if a.only and not re.search(a.only,field):continue
 branch='left;' if a.unit_name=='neon' and ('_entail_wit_' in field or '_return_wit_' in field) else ''
 proof=f'Proof.\n unfold {field};{branch}intros;pre_process;subst.\n all:try n_init_range.\n all:try(unfold '+', '.join(layouts)+').\n all:csimpl.\n all:try c10_read_window.\n all:repeat c10_full_to_undef.\n all:rewrite ?Z.sub_diag,?Z.sub_0_r,?n_u64_repr,?n_partial_zero in *.\n all:try rewrite n_partial_finished by lia.\n all:entailer_with ltac:(assumption || lia).\n all:try(c10_restore_any_window;try c10_read_window;entailer_with ltac:(assumption || lia)).\n all:try ring.\n all:rewrite ?Z.add_0_r in *.\n all:try reflexivity.\nQed.\n'
 if field.startswith(('min_','doz_')):
  m=re.search(r'Lemma proof_of_'+re.escape(field)+r'\s*:.*?\n(Proof\..*?Qed\.)',helper,re.S);assert m;proof=m[1]+'\n'
 manual=dirs['Manual']/(field+'.proof')
 if manual.exists():proof=manual.read_text()
 f=dirs['VCs']/(field+'.v');f.write_text(header+f'Lemma proof_of_{field} : {field}.\n'+proof+f'Print Assumptions proof_of_{field}.\n');files.append(f)
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:
 for row in ex.map(lambda f:compile(f,a.timeout),files):records.append(row);print(row['file'],row['rc'],round(row['seconds'],2),flush=True)
passed=[x for x in records if x['file'].startswith('VCs/') and x['rc']==0];failed=[x for x in records if x['file'].startswith('VCs/') and x['rc']!=0]
complete=len(files)==len(fields) and not failed
if complete:
 text=f'From {namespace} Require Import {goal_name}.\nFrom NeonVCs Require Import '+' '.join(fields)+'.\nModule Final <: VC_Correct.\n'
 for f in fields:text+=f'Definition proof_of_{f} := {f}.proof_of_{f}.\n'
 text+='End Final.\n'
 for f in fields:text+=f'Print Assumptions Final.proof_of_{f}.\n'
 path=dirs['VCs']/'FinalCheck.v';path.write_text(text);row=compile(path);records.append(row);complete=row['rc']==0
 if complete:
  allowed={line.split('#')[0].strip().split()[0] for line in (REPO/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if line.split('#')[0].strip()};short={x.rsplit('.',1)[-1] for x in allowed};log=(R/row['log']).read_text();names=set(re.findall(r'^([A-Za-z_][A-Za-z0-9_.]*)\s*:',log,re.M))-{'Axioms'};bad=sorted(names-allowed-short)
  if 'addr_of_arrow_field_inv' in log:bad.append('FORBIDDEN inverse')
  (R/'assumptions.json').write_text(json.dumps(dict(assumptions=sorted(names),unexpected=bad),indent=2)+'\n');complete=not bad
status(partial=not complete,profile_complete=complete,total_fields=len(fields),selected=len(files),passed=len(passed),failed=len(failed))
print('NEON fields',len(passed),'passed',len(failed),'failed of',len(fields),'profile complete',complete,flush=True)
raise SystemExit(0 if complete else 3)
