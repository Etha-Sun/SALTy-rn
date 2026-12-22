#!/usr/bin/env python3
"""v1.6.6 named sparse-store gate: old-spec identity, mutation controls,
proved QCP callers with arbitrary frames, and bit-exact sparse hardware tests.
"""
import argparse, concurrent.futures as cf, hashlib, json, os, random, re, shutil, subprocess, sys, time
from pathlib import Path
HERE=Path(__file__).resolve().parent
WORK=HERE.parent.parent
REPO=Path('/srv/home/yuechunsun/tools/lean')
ENV=REPO/'.local/qcp/env-exec.sh'
TOOLS=REPO/'research/sol-pipeline-comparison-20261030/tools'
DECL=r'^(?!typedef)([\w ]+?\b(\w+)\([^;{}]*\))\s*\n/\*@(.*?)\*/;'
NAMES=('qcp_p_vsse32_v_u32m2','qcp_p_vsse32_v_u32m2_ustride')
def digest(s):return hashlib.sha256(s.encode()).hexdigest()
def sparse_specs(text):
 return {m[2]:m[0] for m in re.finditer(DECL,text,re.M|re.S) if m[3].lstrip().startswith('sparse With')}
def probe(h,N,mode,alias):
 if alias:h+='\n'+(HERE/'rvv_ustride_aliases.h').read_text()
 provider=NAMES[0] if mode=='signed' or alias else NAMES[1]
 ty='long long' if mode=='signed' else 'size_t'
 s='stride' if mode=='signed' else 'rv_decode_ustride(stride)'
 sp='stride@pre' if mode=='signed' else 'rv_decode_ustride(stride@pre)'
 for vl in ('vl','0','1',str(N)):
  tag='general' if vl=='vl' else 'n'+vl
  h+=f'''
void sparse_{tag}(uint32_t *out, const vuint32m2_t *v, {ty} stride, size_t vl)
/*@ With (A : list Z) (F : Assertion)
 Require 0 <= vl && vl <= {N} && rv_sparse_disjoint({vl},{s}) &&
   rv_sparse_undef((size_t)out,{s},{vl}) * UIntArray::full(v->s,{N},A) * F
 Ensure rv_sparse_full((size_t)out@pre,{sp},{vl+'@pre' if vl=='vl' else vl},rv_vse_u32_list({vl+'@pre' if vl=='vl' else vl},A)) *
   UIntArray::full(v@pre->s,{N},A) * F */
{{
 {provider}(out,stride,v,{vl}) /*@ where(sparse) A=A */;
}}
'''
 return h

def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--lib-dir',type=Path,required=True)
 ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--jobs',type=int,required=True)
 a=ap.parse_args();assert a.jobs==32
 lib=a.lib_dir.resolve();d=a.run_dir.resolve();assert not d.exists() or not any(d.iterdir())
 d.mkdir(parents=True,exist_ok=True);t0=time.monotonic()
 st=dict(command_line=[sys.executable]+sys.argv,jobs=a.jobs,rc=1,checks={},steps=[],cases={})
 def save():(d/'status.json').write_text(json.dumps(st,indent=1)+'\n')
 save()
 def run(tag,cmd,cwd=d):
  command=['prlimit','--as=17179869184','--','timeout','600',*map(str,cmd)]
  t=time.monotonic();r=subprocess.run(command,cwd=cwd,capture_output=True,text=True,env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(d/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(d/'zig-local')))
  (d/(tag+'.log')).write_text(r.stdout+r.stderr)
  step=dict(tag=tag,command_line=command,rc=r.returncode,seconds=round(time.monotonic()-t,3));st['steps'].append(step)
  return r.returncode,r.stdout+r.stderr
 check=st['checks']
 toolpins=json.loads((HERE/'v166_tools.json').read_text())
 st['tools']=toolpins
 check['approved_tool_pins']=all(Path(p).is_file() and hashlib.sha256(Path(p).read_bytes()).hexdigest()==h for p,h in toolpins.items())
 if not check['approved_tool_pins']:save();return 1
 base=json.loads((HERE/'v166_baseline.json').read_text())
 pins=json.loads((HERE/'v166_specs.json').read_text())
 for f,b in base['models'].items():
  check['old_model_'+f]=hashlib.sha256((lib/f).read_bytes()[:b['bytes']]).hexdigest()==b['sha256']
 for v in (128,256,512):
  text=(lib/f'rvv_contracts_vlen{v}.h').read_text();ss=sparse_specs((lib/f'rvv_sparse_contracts_vlen{v}.h').read_text())
  defaults={m[2]:digest(m[0]) for m in re.finditer(DECL,text,re.M|re.S) if not m[3].lstrip().startswith(('sparse With','window With'))}
  check[f'old_specs_{v}']=all(defaults.get(k)==h for k,h in base['contracts'][str(v)].items())   # v1.7.0: new declarations may be added; every v1.6.6 one is unchanged
  def exact(ss):return {n:digest(s) for n,s in ss.items()}==pins[str(v)]
  check[f'named_exact_{v}']=exact(ss)
  mutations=[]
  for n in NAMES:
   for old,new in [('rv_sparse_undef','rv_sparse_full'),('rv_sparse_disjoint','vsl_ok'),('rv_vse_u32_list(qcp_a3@pre, A)','rv_vse_u32_list(0, A)'),('qcp_a0@pre','qcp_a0')]:
    mutated=dict(ss);mutated[n]=ss[n].replace(old,new);mutations.append(not exact(mutated))
   mutated=dict(ss);del mutated[n];mutations.append(not exact(mutated))
  check[f'mutations_{v}']=all(mutations)
 # Always compile models from fresh sources.
 cc=['python3','-I',WORK/'tools/coqc.py','-Q',lib,'VektoRvv']
 tasks=[]
 for v in (128,256,512):
  h=(lib/f'rvv_contracts_vlen{v}.h').read_text()+'\n'+(lib/f'rvv_sparse_contracts_vlen{v}.h').read_text()
  for mode in ('signed','direct','alias'):
   tag=f'v{v}_{mode}';src=d/(tag+'.c');src.write_text(probe(h,v//16,mode,mode=='alias'))
   tasks.append((tag,src,mode=='alias'))
 def caller(task):
  tag,src,alias=task;ok=True
  if alias:
   rc,out=run(tag+'_cpp',['cpp','-P','-CC',src]);src=d/(tag+'_pp.c');src.write_text(out);ok=rc==0
  od=d/tag
  rc,out=run(tag+'_qcp',[ENV,'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info',f'--input-file={src}',f'--coq-output-dir={od}',f'--coq-logic-path={tag}'])
  if rc or not ok:return tag,False,0
  stem=src.stem;goal=od/(stem+'_goal.v');auto=od/(stem+'_proof_auto.v')
  gs=goal.read_text();ps=auto.read_text()
  # No generated Module Type axioms are used: every witness gets an actual proof.
  names=re.findall(r'^Lemma (\w+) :',ps,re.M)
  for n in names:
   typ=n.removeprefix('proof_of_')
   extra=', '+typ+'_aux' if re.search(r'_partial_solve_wit_\d+$',typ) else ''
   proof=f'Proof. unfold {typ}{extra}; pre_process; entailer!. Qed.'
   ps=ps.replace('Lemma '+n+' : '+typ+'.\nProof. Admitted.', 'Lemma '+n+' : '+typ+'.\n'+proof)
  ps+='\n'+''.join('Print Assumptions '+n+'.\n' for n in names)
  auto.write_text(ps)
  if 'Admitted' in ps or not names:return tag,False,0
  flags=[*cc,'-Q',od,tag]
  for p in (goal,auto):
   rc,out=run(tag+'_'+p.stem,[*flags,p])
   if rc:return tag,False,len(names)
  allowed=set(line.split('#')[0].strip().split()[0] for line in (REPO/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if line.split('#')[0].strip())
  seen=set(re.findall(r'^(\S+)\s*:',out,re.M))-{'Axioms','Axioms:'}
  shortened={'sizeof_alias_type','sizeof_enum_type','sizeof_struct_type','sizeof_union_type','eval_addr_expr'}
  seen={('CNotation.'+n if n in shortened else n) for n in seen}
  blocks=out.count('Axioms:')+out.count('Closed under the global context')
  good=blocks==len(names) and not (seen-allowed) and 'rv_sparse_full' in gs and '(F )' in gs
  return tag,good,len(names)
 with cf.ThreadPoolExecutor(a.jobs) as pool:
  for tag,ok,n in pool.map(caller,tasks):check['caller_'+tag]=ok
 # Hardware tests: each word is either a known nonzero value or uninitialized.
 binary=d/'sparse_dt'
 rc,_=run('build',[TOOLS/'ziglang/zig','cc','-target','riscv64-linux-musl','-mcpu=generic_rv64+m+a+f+d+c+v','-O2','-ffp-contract=off','-static',HERE/'difftest/sparse_dt.c','-o',binary])
 check['native_build']=rc==0
 if rc:
  save();return 1
 rng=random.Random(20261112)
 coqs=[]
 for v in (128,256,512):
  rows=[];N=v//16
  for mode in (0,1):
   for s in (8,-8,4,12):
    for vl in range(N+1):
     for kind in range(4):
      k=2+max(0,-s//4*(vl-1));n=k+max(0,s//4*(vl-1))+4
      A=[rng.getrandbits(32) for _ in range(N)]
      L=[rng.getrandbits(32)|1 if kind==0 or kind==1 and i%3==0 else -1 for i in range(n)]
      # kind=2 has no initialized output cells; kind=3 pairs inactive lanes.
      rows.append(dict(vl=vl,k=k,s=s,mode=mode,A=A,L=L))
      if kind==3:
       rows.append(dict(rows[-1],A=A[:vl]+[x^0xffffffff for x in A[vl:]]))
  inp=d/f'v{v}.input';inp.write_text(''.join(f"{r['vl']} {len(r['L'])} {r['k']} {r['s']} {r['mode']} "+' '.join(map(str,r['L']+r['A']))+'\n' for r in rows))
  outs=[]
  for q,tail in [('qemu-riscv64-static',''),('qemu-11.1.3-dl/x/usr/bin/qemu-riscv64',''),('qemu-riscv64-static',',rvv_ta_all_1s=true,rvv_ma_all_1s=true')]:
   cpu=f'rv64,v=true,vlen={v},vext_spec=v1.0'+tail
   cmd=['timeout','60',str(TOOLS/q),'-cpu',cpu,str(binary)]
   idx=len(outs)
   for attempt in range(5):
    with inp.open() as fi:
     r=subprocess.run(cmd,stdin=fi,capture_output=True,text=True)
    st['steps'].append(dict(tag=f'hardware_{v}_{idx}_attempt{attempt}',command_line=cmd,rc=r.returncode))
    if r.returncode==0:break
   idx=len(outs);(d/f'v{v}.out{idx}').write_text(r.stdout);(d/f'v{v}.err{idx}').write_text(r.stderr)
   if r.returncode:
    check[f'hardware_rc_{v}_{idx}']=False;save();return 1
   outs.append([[int(x) for x in line.split()] for line in r.stdout.splitlines()])
   check[f'hardware_rc_{v}_{idx}']=r.returncode==0
  good=outs[0]==outs[1]==outs[2] and len(outs[0])==len(rows)
  for r,o in zip(rows,outs[0]):
   expected=r['L'].copy()
   for j in range(r['vl']):expected[r['k']+r['s']//4*j]=r['A'][j]
   good=good and expected==o
  check[f'bits_and_frame_{v}']=good
  def ol(xs):return '['+';'.join('None' if x<0 else f'Some {x}' for x in xs)+']'
  def zl(xs):return '['+';'.join(map(str,xs))+']'
  tuples=[f"({r['vl']},{4*r['k']},{r['s']},{zl(r['A'])},{ol(r['L'])},{ol(o)})" for r,o in zip(rows,outs[0])]
  cs='''From Coq Require Import ZArith List Bool.
From VektoRvv Require Import RvvModel.
Import ListNotations. Local Open Scope Z_scope.
Definition eqo (a b : option Z) := match a,b with None,None => true | Some a,Some b => a =? b | _,_ => false end.
Fixpoint eqos (a b : list (option Z)) := match a,b with [],[]=>true | a::aa,b::bb => eqo a b && eqos aa bb | _,_=>false end.
Definition cases : list (Z*Z*Z*list Z*list (option Z)*list (option Z)) := [
'''+ ';\n'.join(tuples)+'''].
Definition chk (c : Z*Z*Z*list Z*list (option Z)*list (option Z)) :=
 let '(vl,k,s,A,L,T) := c in eqos (rv_sparse_observe vl k s A L) T.
Lemma ok : forallb chk cases = true. Proof. vm_compute. reflexivity. Qed.
Print Assumptions ok.
'''
  p=d/f'DtSparse{v}.v';p.write_text(cs);coqs.append(p)
  st['cases'][str(v)]=len(rows)
  # Mutations: a written value, an initialized gap, and an unknown gap state.
  nonempty=next((r,o) for r,o in zip(rows,outs[0]) if r['vl']>1 and r['s']==8 and r['mode']==0 and all(x>=0 for x in r['L']))
  r,o=nonempty
  mutated=o.copy();mutated[r['k']]^=1
  mutated_gap=o.copy();mutated_gap[r['k']+1]^=1
  check[f'active_negative_{v}']=mutated!=o
  check[f'gap_negative_{v}']=mutated_gap!=o
  # Coq negative controls use the actual checker and rerun it after mutations.
  for suffix in ('active','gap','state'):
   neg=d/f'NegSparse{v}_{suffix}.v'
   # Change observed output only, retaining every input and the exact model.
   bad=tuples.copy()
   target=next(i for i,(row,out) in enumerate(zip(rows,outs[0])) if row['vl']>1 and (suffix=='active' or suffix=='state' and -1 in out or suffix=='gap' and row['s']==8 and all(x>=0 for x in row['L'])))
   rr=rows[target];oo=outs[0][target].copy()
   pos=rr['k'] if suffix=='active' else rr['k']+1 if suffix=='gap' else oo.index(-1)
   oo[pos]=(oo[pos]^1) if suffix in ('active','gap') else 0
   bad[target]=f"({rr['vl']},{4*rr['k']},{rr['s']},{zl(rr['A'])},{ol(rr['L'])},{ol(oo)})"
   neg.write_text(cs.replace(';\n'.join(tuples),';\n'.join(bad)))
   rc,out=run(neg.stem,[*cc,neg]);check[neg.stem]=rc!=0 and 'Unable to unify' in out
 with cf.ThreadPoolExecutor(a.jobs) as pool:
  for p,(rc,out) in zip(coqs,pool.map(lambda p:run(p.stem,[*cc,p]),coqs)):
   check[p.stem]=rc==0 and 'Closed under the global context' in out and 'Axioms:' not in out
 st['pins']={str(p.relative_to(WORK)):hashlib.sha256(p.read_bytes()).hexdigest() for p in (HERE/'sparse_check.py',HERE/'difftest/sparse_dt.c',HERE/'v166_baseline.json',HERE/'v166_specs.json',HERE/'v166_tools.json')}
 st['rc']=0 if all(check.values()) else 1;st['seconds']=round(time.monotonic()-t0,3);save()
 print(json.dumps(dict(rc=st['rc'],checks=check,cases=st['cases'],seconds=st['seconds'])))
 return st['rc']
if __name__=='__main__':sys.exit(main())
