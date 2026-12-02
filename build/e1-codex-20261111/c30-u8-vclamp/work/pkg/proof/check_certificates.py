#!/usr/bin/env python3
"""Assemble and audit all fields of the generated VC module, never admitted stubs."""
import argparse,pathlib,re,json,subprocess,os,time
import gates
p=argparse.ArgumentParser();p.add_argument('--repo',type=pathlib.Path,required=True);p.add_argument('--models',type=pathlib.Path,required=True);p.add_argument('--units',type=pathlib.Path,required=True);p.add_argument('--proofs',type=pathlib.Path,required=True);p.add_argument('--run-dir',type=pathlib.Path,required=True);p.add_argument('--isas',nargs='+',required=True);a=p.parse_args()
pkg=pathlib.Path(__file__).resolve().parents[1];root=a.repo.resolve();rd=a.run_dir.resolve();rd.mkdir(parents=True,exist_ok=False);flags=[];commands=[];audits=[];requires=[]
for n in ['C30','C30Strategies','VektoRvv','NeonLib','u8_mixed']:flags+=['-Q',str(a.models.resolve()/n),n]
def run(label,path):
 cmd=['timeout','1200','prlimit','--as=34359738368','--','python3',str(pkg/'proof/coqc.py'),*flags,str(path)];t=time.monotonic();r=subprocess.run(cmd,capture_output=True,text=True,env=dict(os.environ,VEKTO_REPO_ROOT=str(root)));(rd/(label+'.log')).write_text(r.stdout+r.stderr);commands.append(dict(argv=cmd,rc=r.returncode,wall_seconds=time.monotonic()-t));assert r.returncode==0,label
 return r.stdout
try:
 for isa in a.isas:
  unit=a.units.resolve()/isa;proof=a.proofs.resolve()/isa;s=json.loads((proof/'status.json').read_text());goal=(unit/'qcp/kernel_goal.v').read_text();names=re.findall(r'^Axiom proof_of_(\w+)\s*:',goal,re.M)
  assert s['total']==s['proved']==len(names)>0 and {x['name'] for x in s['results']}==set(names)
  ns='C30Neon' if isa=='neon' else ('C30Spec'+isa[4:] if isa.startswith('spec') else 'C30Rvv'+isa[3:]);pn='C30VC'+isa;cn='C30Checked'+isa
  d=rd/isa;d.mkdir();flags+=['-Q',str(unit/'qcp'),ns,'-Q',str(proof),pn,'-Q',str(d),cn]
  if (unit/'layout').exists():flags+=['-Q',str(unit/'layout'),'C30Layout'+isa]
  mods=[x['module'] for x in s['results']];strategies=['c30_array_strategy_proof']+(['c30_compare_array_strategy_proof'] if isa.startswith('spec') else [])
  text=f'From {ns} Require Import kernel_goal.\nFrom {pn} Require Import '+ ' '.join(mods)+'.\nFrom C30Strategies Require Import '+' '.join(strategies)+'.\n'
  if isa=='neon':text+='From u8_mixed Require Import u8_mixed_strategy_proof.\n';strategies+=['u8_mixed_strategy_proof']
  text+='Module Checked : VC_Correct.\n'+''.join('Include '+x+'.\n' for x in strategies+mods)+'End Checked.\n';(d/'Final.v').write_text(text);run('final-'+isa,d/'Final.v');requires.append(cn+'.Final');audits += [cn+'.Final.Checked.proof_of_'+n for n in names]
 for ns,stem in [('C30Strategies','c30_array'),('C30Strategies','c30_compare_array'),('u8_mixed','u8_mixed')]:
  text=(a.models.resolve()/ns/(stem+'_strategy_goal.v')).read_text();names=re.findall(r'^\s*Axiom (\w+)_correctness',text,re.M);assert names
  requires.append(ns+'.'+stem+'_strategy_proof');audits += [ns+'.'+stem+'_strategy_proof.'+n+'_correctness' for n in names]
 audits+=['C30.Witness.c30_minvl_ok'];requires.append('C30.Witness')
 audit=rd/'Audit.v';audit.write_text('Require '+' '.join(requires)+'.\n'+''.join('Print Assumptions '+n+'.\n'for n in audits));log=run('all-assumptions',audit);seen=gates.audit_assumptions(log,root/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt',len(audits));status=dict(passed=True,proof_complete=True,fields_audited=len(audits),assumptions=seen,commands=commands)
except Exception as e:status=dict(passed=False,proof_complete=False,error=repr(e),commands=commands);raise
finally:(rd/'status.json').write_text(json.dumps(status,indent=2)+'\n')
