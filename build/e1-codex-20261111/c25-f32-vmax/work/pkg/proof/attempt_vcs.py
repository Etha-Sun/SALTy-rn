#!/usr/bin/env python3
from environment import PKG,ROOT,LIB,ENV
import json,sys,re,subprocess,shutil,time
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
rd=Path(sys.argv[1]).resolve();side=sys.argv[2]
flags=json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
base=['-Q',rd/'coq/VektoRvv','VektoRvv','-Q',rd/'coq/NeonLib','NeonLib','-Q',rd/'coq/C25','C25','-Q',rd/'coq/C25Strategies','C25Strategies','-Q',rd/'coq/C25NeonStrategies','C25NeonStrategies']
def coq(label,f,extra=()):
 cmd=['timeout','300','prlimit','--as='+str(32*1024**3),'--',str(ENV),*flags,*map(str,base),*map(str,extra),str(f)]
 t=time.monotonic();p=subprocess.run(cmd,capture_output=True,text=True);(rd/(label+'.log')).write_text(p.stdout+p.stderr)
 return dict(label=label,argv=cmd,rc=p.returncode,seconds=time.monotonic()-t)
if side=='prepare':
 records=[]
 for ns,src,name in [('C25Strategies',PKG/'proof/strategies/c25_array.strategies','c25_array'),('C25NeonStrategies',LIB/'neon/strategies/neon_array.strategies','neon_array'),('C25Strategies',PKG/'proof/strategies/c25_compare_array.strategies','c25_compare_array')]:
  d=rd/'coq'/ns;d.mkdir(exist_ok=True)
  cmd=[str(ENV),'StrategyCheck','--arch=64','--endian=little','--no-exec-info','--input-file='+str(src),'--coq-output-dir='+str(d),'--coq-logic-path='+ns]
  p=subprocess.run(cmd,capture_output=True,text=True,timeout=120);records.append(dict(argv=cmd,rc=p.returncode,timeout_seconds=120));(rd/(name+'-generate.log')).write_text(p.stdout+p.stderr);assert p.returncode==0
  proof=PKG/f'proof/coq/{name}_strategy_proof.v' if name.startswith('c25') else LIB/'neon/strategies/neon_array_strategy_proof.v'
  text=proof.read_text().replace('From neon_array Require Import','From C25NeonStrategies Require Import')
  (d/(name+'_strategy_proof.v')).write_text(text)
  for n in [name+'_strategy_goal',name+'_strategy_proof']:
   x=coq(n,d/(n+'.v'));records.append(x);assert x['rc']==0,x
 (rd/'strategy-status.json').write_text(json.dumps(dict(commands=records,partial=False,rc=0),indent=2)+'\n')
 sys.exit(0)
unit=rd/side; out=unit/('proofs'+sys.argv[sys.argv.index('--round')+1] if '--round' in sys.argv else 'proofs');out.mkdir(exist_ok=False)
ns='C25'+side;layout='C25NeonLayout' if side=='neon' else 'C25Layout'+side
base+=['-Q',unit/'qcp',ns,'-Q',out,ns+'VC']
if not side.startswith('spec'):base+=['-Q',unit/'layout',layout]
stem='kernel' if side.startswith('spec') else 'flat'
x=coq('goal-type-'+side,unit/f'qcp/{stem}_goal.v');assert x['rc']==0,x
stub=(unit/f'qcp/{stem}_proof_auto.v').read_text();preamble=stub[:stub.index('Lemma ')]+'\nFrom VektoRvv Require Import RvvModel.\nFrom C25 Require Import Memory NeonLists Observation SpecMemory.\n'
goal=(unit/f'qcp/{stem}_goal.v').read_text();names=re.findall(r'^Axiom proof_of_(\w+)\s*:',goal,re.M)
def one(item):
 i,name=item;f=out/f'VC{i:03}.v'
 setup='unfold '+name+'; '
 if f'Definition {name}_aux' in goal:setup+='intro Hpure; unfold '+name+'_aux; '
 body=r'''pre_process; try unfold UndefStructPredfloat32x4_t; try unfold UndefStructPredfloat32x2_t; try unfold UndefStructPredvfloat32m8_t;
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *; csimpl;
 try pose proof (Z.quot_rem batch_pre 4 ltac:(lia));
 try pose proof (Z.quot_rem batch 4 ltac:(lia));
 entailer!; try subst input_a; try subst input_b; try subst output;
 repeat match goal with |- context[?p + ?k * 4 - ?p] => replace (p+k*4-p) with (k*4) by lia end;
 rewrite ?Z.quot_mul, ?Z.rem_mul by lia; try lia; try apply UIntArray.full_to_undef_full;
 try (apply FloatArray.undef_full_split_to_undef_full; lia);
 try (assert (Htailcases : batch=0 \/ batch=4 \/ batch=8 \/ batch=12) by (apply aligned_tail_cases; lia || assumption);
 destruct Htailcases as [E|[E|[E|E]]]; subst batch; cbn in *; lia).
'''
 if re.search(r'_pure$',name) or re.search(r'entail|return',name):
  body='first [solve [left; '+body.rstrip().rstrip('.')+'] | solve [right; '+body.rstrip().rstrip('.')+'] | solve ['+body.rstrip().rstrip('.')+']].\n'
 proof='Proof. '+setup+body+'Qed.\n'
 manual=PKG/'proof/manual'/('spec' if side.startswith('spec') else (side if side=='neon' else '128'))/(name+'.v.inc')
 if manual.exists():
  proof=manual.read_text()
  if side.isdigit():proof=re.sub(r'\b32\b',str(int(side)//4),proof)
 f.write_text(preamble+f'\nLemma proof_of_{name} : {name}.\n'+proof)
 x=coq(side+'-'+f.stem,f);x['name']=name;return x
items=list(enumerate(names))
if '--only' in sys.argv:items=[x for x in items if x[1] in sys.argv[sys.argv.index('--only')+1].split(',')]
jobs=int(sys.argv[sys.argv.index('--jobs')+1]) if '--jobs' in sys.argv else 8
with ThreadPoolExecutor(max_workers=jobs) as pool:res=list(pool.map(one,items))
status=dict(jobs=jobs,partial=len(res)!=len(names) or any(x['rc'] for x in res),whole_kernel_verified=False,total=len(res),proved=sum(x['rc']==0 for x in res),commands=res)
(out/'status.json').write_text(json.dumps(status,indent=2)+'\n');print(side,status['proved'],status['total'])

sys.exit(3 if status["partial"] else 0)
