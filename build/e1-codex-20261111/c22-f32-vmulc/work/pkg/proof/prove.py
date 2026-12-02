#!/usr/bin/env python3
"""Independent fresh VC compilation; failure is retained, never admitted."""
import argparse,concurrent.futures,json,re,resource,subprocess,time,sys
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--run-dir',type=Path,required=True);p.add_argument('--isa',choices=['neon','rvv','spec'],required=True);p.add_argument('--jobs',type=int,default=8);p.add_argument('--only');p.add_argument('--suffix',default='proofs');p.add_argument('--vlen',type=int,default=128);p.add_argument('--final',action='store_true');a=p.parse_args()
root=a.repo.resolve();rd=a.run_dir.resolve();tag=a.isa+('' if a.vlen==128 else str(a.vlen));unit=rd/('unit-'+tag);out=unit/a.suffix;out.mkdir(exist_ok=True)
goal=(unit/'qcp/flat_goal.v').read_text();stub=(unit/'qcp/flat_proof_auto.v').read_text();header=stub[:stub.index('Lemma ')]
names=re.findall(r'^Axiom proof_of_(\w+)\s*:',goal,re.M)
flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];env=root/'.local/qcp/env-exec.sh'
base=[]
for physical,logical in [('rvv','VektoRvv'),('neon','NeonLib'),('own','C22'),('strat','C22Strategies'),('nstrat','C22NeonStrategies')]:base+=['-Q',rd/physical,logical]
base+=['-Q',unit/'qcp','C22'+tag]
if (unit/'layout').is_dir():base+=['-Q',unit/'layout','C22Layout'+a.isa+str(a.vlen)]
base+=['-Q',out,'C22VC'+tag]
manual=Path(__file__).resolve().parent/'manual';manual.mkdir(exist_ok=True)
def one(item):
    index,name=item;path=out/f'VC{index:03}.v';setup='unfold '+name+'; '
    if re.fullmatch(r'\w+_partial_solve_wit_\d+',name) and f'Definition {name}_aux' in goal:setup+='intro Hpure; unfold '+name+'_aux; '
    tactic='''pre_process; try unfold UndefStructPredvfloat32m8_t; try unfold UndefStructPredfloat32x4_t; try unfold UndefStructPredfloat32x2_t;
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *;
 csimpl; repeat rewrite local_field_address; entailer!; rewrite ?Z.sub_diag in *; rewrite ?Z.rem_0_l, ?Z.quot_0_l in *;
 try change (4 <> 0)%Z; try lia; try (apply Z.quot_pos; lia);
 try (apply FloatArray.undef_full_split_to_undef_full; lia)'''
    if name.endswith('_pure'):body='Proof. '+setup+'first [solve [left; '+tactic+'] | solve [right; '+tactic+'] | solve ['+tactic+']]. Qed.\n'
    else:body='Proof. '+setup+tactic+'. Qed.\n'
    if (manual/(name+'.v.inc')).exists():body=(manual/(name+'.v.inc')).read_text()
    if a.isa=='spec':body=body.replace('csimpl;', 'cbn [singleton32 Znth same_bits] in *; csimpl;')
    if a.isa=='rvv':body=re.sub(r'\b32\b',str(a.vlen//4),body)
    path.write_text(header+'\nFrom C22 Require Import Address Memory NeonLane.\n'+f'Lemma proof_of_{name} : {name}.\n'+body)
    cmd=['timeout','180','prlimit','--as=34359738368','--',str(env),*map(str,flags+base),str(path)]
    start=time.monotonic();r=subprocess.run(cmd,capture_output=True,text=True);(out/f'VC{index:03}.log').write_text(r.stdout+r.stderr)
    z=dict(name=name,file=path.name,rc=r.returncode,seconds=time.monotonic()-start,argv=cmd,maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    print(index,name,r.returncode,flush=True);return z
items=[(i,n) for i,n in enumerate(names) if not a.only or re.search(a.only,n)]
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:result=list(pool.map(one,items))
passed=sum(x['rc']==0 for x in result);status=dict(argv=sys.argv,jobs=a.jobs,total=len(names),attempted=len(items),proved=passed,partial=True,whole_kernel_verified=False,commands=result)
status['rc']=3
if a.final and len(items)==len(names) and passed==len(names):
    ns='C22VC'+tag
    imports=['From C22'+tag+' Require Import flat_goal.',
             'Require C22Strategies.c14_array_strategy_proof.',
             'Require C22Strategies.scalar_strategy_proof.',
             'Require C22NeonStrategies.neon_array_strategy_proof.']
    imports += ['Require '+ns+f'.VC{i:03}.' for i in range(len(names))]
    text='\n'.join(imports)+'\nModule Checked : VC_Correct.\nInclude C22Strategies.c14_array_strategy_proof.\n'
    if a.isa=='neon':text+='Include C22NeonStrategies.neon_array_strategy_proof.\n'
    if a.isa=='spec':text+='Include C22Strategies.scalar_strategy_proof.\n'
    text+='\n'.join(f'Definition proof_of_{n} := {ns}.VC{i:03}.proof_of_{n}.' for i,n in enumerate(names))+'\nEnd Checked.\n'
    (out/'Final.v').write_text(text)
    def compile_final(name):
        cmd=['timeout','300','prlimit','--as=34359738368','--',str(env),*map(str,flags+base),str(out/(name+'.v'))]
        start=time.monotonic();r=subprocess.run(cmd,capture_output=True,text=True);(out/(name+'.log')).write_text(r.stdout+r.stderr)
        status['commands'].append(dict(name=name,argv=cmd,rc=r.returncode,seconds=time.monotonic()-start))
        if r.returncode:raise RuntimeError(name+': '+r.stderr[-600:])
        return r.stdout+r.stderr
    try:
        compile_final('Final')
        fields=[]
        for directory,prefix in [('strat','c14_array')]+([('nstrat','neon_array')] if a.isa=='neon' else [])+([('strat','scalar')] if a.isa=='spec' else []):
            fields+=re.findall(r'^\s*Axiom (\w+_correctness)\s*:',(rd/directory/(prefix+'_strategy_goal.v')).read_text(),re.M)
        checks='Require '+ns+'.Final.\n'+ '\n'.join(f'Print Assumptions {ns}.Final.Checked.proof_of_{n}.' for n in names)+'\n'
        checks+='\n'.join(f'Print Assumptions {ns}.Final.Checked.{n}.' for n in fields)+'\n'
        (out/'Assumptions.v').write_text(checks);txt=compile_final('Assumptions')
        allowed={x.split('#')[0].strip() for x in (root/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if x.split('#')[0].strip()}
        used=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',txt,re.M))-{'Axioms'}
        assert not used-allowed,sorted(used-allowed)
        blocks=txt.count('Axioms:')+txt.count('Closed under the global context')
        assert blocks==len(names)+len(fields),(blocks,len(names),len(fields))
        status.update(rc=0,partial=False,all_body_obligations_checked=True,assumption_blocks=blocks,assumptions=sorted(used))
    except Exception as e:status.update(rc=1,error=repr(e))
(out/'status.json').write_text(json.dumps(status,indent=2)+'\n');print('proved',passed,'of',len(items),'rc',status['rc']);sys.exit(status['rc'])
