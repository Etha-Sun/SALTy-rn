#!/usr/bin/env python3
"""Construct a concrete heap for the Require extracted from the actual public caller VC."""
import argparse,hashlib,json,re,shutil,subprocess,sys,time
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P)
a=argparse.ArgumentParser();a.add_argument('--vlen',type=int,required=True);a.add_argument('--support',required=True);a.add_argument('--unit',required=True);a.add_argument('--run-dir',required=True);a.add_argument('--jobs',type=int,default=8);args=a.parse_args()
D=Path(args.run_dir).resolve();D.mkdir(parents=True,exist_ok=False);S=Path(args.support).resolve();U=Path(args.unit).resolve();src=U/'kernel_goal.v';goal=src.read_text();N=args.vlen//4;NS='RsumWitness'+str(args.vlen)
start=goal.index('Definition equivalent_partial_solve_wit_1_aux');body=goal[start:goal.index('|--',start)];pos=body.index('forall')+6;bind=[]
while True:
 while body[pos].isspace():pos+=1
 if body[pos]!='(':break
 begin=pos;depth=0
 while True:
  depth+=(body[pos]=='(')-(body[pos]==')');pos+=1
  if not depth:break
 bind.append(body[begin+1:pos-1])
variables=[b.split(':',1)for b in bind if not b.startswith('PreH')];pure=[b.split(':',1)[1].strip()for b in bind if b.startswith('PreH')]
spatial=[l.strip().lstrip('*').strip()for l in body[pos:].splitlines()];spatial=[l for l in spatial if l.startswith('(')and not l.startswith('((( &(')]
assert len(pure)==8 and len(spatial)==3
statement='Definition equivalent_pre_satisfiable : Prop :=\n exists '+' '.join('('+n.strip()+':'+t.strip()+')'for n,t in variables)+' (s:model),\n '+' /\\ '.join(pure)+' /\\ ('+' ** '.join(spatial)+') s.\n'
header=goal[:goal.index('(*----- Function')]+f'From RsumWitness{args.vlen} Require Import HeapHelpers.\nImport ListNotations.\n'
proof='Theorem equivalent_pre_nonempty : equivalent_pre_satisfiable.\nProof.\n'
addresses=list(range(4096,4112))+list(range(8192,8196))+list(range(12288,12292))
for i,p in enumerate(addresses):proof+=f' destruct(sc_good {p} 0)as[s{i}[H{i}[G{i} M{i}]]];[change(0<={p}<=18446744073709551615);lia|lia|].\n'
chains={};allmaps=[]
for label,inds in [('inp',list(range(16))),('outa',list(range(16,20))),('outb',list(range(20,24)))]:
 cur=f's{inds[0]}';hp=f'H{inds[0]}';gp=f'G{inds[0]}';maps=[f'M{inds[0]}'];terms=[f'{addresses[inds[0]]} # Char |-> 0'];chain=terms[0]
 for k,i in enumerate(inds[1:],1):
  new=label+str(k);rewrite=', '.join(maps+[f'M{i}'])
  proof+=f' destruct(good_sep _ _ {cur} s{i} {hp} H{i} {gp} G{i} ltac:(rewrite {rewrite};disj))as[{new}[H{new}[G{new} M{new}]]].\n'
  cur=new;hp='H'+new;gp='G'+new;maps=['M'+new]+maps+[f'M{i}'];chain='('+chain+') ** '+f'({addresses[i]} # Char |-> 0)'
 target='CharArray.full 4096 16 (repeat 0 16)'if label=='inp'else f'{addresses[inds[0]]} # Int |-> 0'
 lemma='char_zero_16_bytes'if label=='inp'else'int_zero_bytes'
 proof+=f' assert(E{label}:({chain}) |-- {target}).\n {{ apply {lemma};try reflexivity. }}\n'
 proof+=f' pose proof(E{label} {cur} {hp})as P{label}.\n'
 chains[label]=(cur,'P'+label,gp,maps)
cur,hp,gp,maps=chains['inp']
for label in ['outa','outb']:
 cs,ch,cg,cm=chains[label];new='all'+label;rewrite=', '.join(maps+cm)
 proof+=f' destruct(good_sep _ _ {cur} {cs} {hp} {ch} {gp} {cg} ltac:(rewrite {rewrite};disj))as[{new}[H{new}[G{new} M{new}]]].\n'
 cur=new;hp='H'+new;gp='G'+new;maps=['M'+new]+maps+cm
proof+=f' exists 16384,12288,8192,0,4096,1,(fun a=>Z.min a {N}),(repeat 0 16),{cur}.\n do 6(split;[cbn;lia|]).\n split;[unfold rs_c004;lia|].\n split;[apply vsl0_positive;apply vsl0_nonempty;lia|].\n'
proof+=f''' assert(EL:(CharArray.full 4096 16(repeat 0 16) ** (8192 # Int |-> 0)) ** (12288 # Int |-> 0) |-- CharArray.full 4096 16(repeat 0 16) ** (8192 # Int |-> 0) ** (12288 # Int |-> 0))by(entailer!).\n exact(EL {cur} {hp}).\nQed.\nPrint Assumptions equivalent_pre_nonempty.\n'''
(D/'Witness.v').write_text(header+statement+proof);shutil.copy2(P/'proof/witness/HeapHelpers.v',D/'HeapHelpers.v')
flags=json.loads((R/'.local/qcp/runtime/coq-flags.json').read_text())['flags']+['-Q',str(S/'neon'),'NeonLib','-Q',str(S/'rvv'),'VektoRvv','-Q',str(S/'spec'),'Qs8Rsum','-Q',str(D),NS];records=[];rc=0
for f in ['HeapHelpers.v','Witness.v']:
 cmd=['timeout','600','prlimit','--as=34359738368','--',str(R/'.local/qcp/env-exec.sh'),*flags,str(D/f)];t=time.monotonic();r=subprocess.run(cmd,capture_output=True,text=True,cwd=D);(D/(f+'.log')).write_text(r.stdout+r.stderr);records.append(dict(command=cmd,rc=r.returncode,seconds=time.monotonic()-t));rc=r.returncode;print(f,rc,flush=True)
 if rc:print((r.stdout+r.stderr)[-1400:]);break
(D/'status.json').write_text(json.dumps(dict(command=[sys.executable,*sys.argv],records=records,source_goal_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),witness_verified=rc==0,partial=True,whole_kernel_verified=False,rc=1 if rc else 3),indent=2)+'\n');sys.exit(1 if rc else 3)
