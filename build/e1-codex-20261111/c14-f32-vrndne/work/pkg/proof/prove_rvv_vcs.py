#!/usr/bin/env python3
"""Compile each freshly generated body obligation independently, never admit a failed VC."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path('/srv/home/yuechunsun/tools/lean')
MANUAL = Path(__file__).resolve().parent/'manual'
ENV = ROOT/'.local/qcp/env-exec.sh'
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('--jobs', type=int, default=32)
ap.add_argument('--run-dir', type=Path, required=True)
ap.add_argument('--vlen', type=int, choices=[128,256,512], required=True)
ap.add_argument('--proof-subdir', default='proofs')
args = ap.parse_args()
assert args.jobs == 32
rd = args.run_dir.resolve()
unit = rd/f'rvv{args.vlen}'
assert re.fullmatch(r'proofs(?:-[a-z0-9]+)*',args.proof_subdir)
out = unit/args.proof_subdir
out.mkdir(exist_ok=False)
goal = (unit/'qcp/kernel_goal.v').read_text()
stub = (unit/'qcp/kernel_proof_auto.v').read_text()
preamble = stub[:stub.index('Lemma ')]
names = re.findall(r'^Axiom proof_of_(\w+)\s*:', goal, re.M)
assert names and len(names) == len(set(names))
flags = json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
extra = ['-Q', str(rd/'coq/VektoRvv'), 'VektoRvv',
         '-Q', str(rd/'coq/C14'), 'C14',
         '-Q', str(rd/'coq/C14Strategies'), 'C14Strategies',
         '-Q', str(unit/'qcp'), 'C14Rvv'+str(args.vlen),
         '-Q', str(unit/'layout'), 'C14Layout'+str(args.vlen),
         '-Q', str(out), 'C14VC'+str(args.vlen)]
allowed = {line.split('#')[0].strip() for line in
           (ROOT/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines()
           if line.split('#')[0].strip()}
started = time.monotonic()


def one(item):
    index, name = item
    path = out/f'VC{index:03}.v'
    setup = f'unfold {name}; '
    if name in ['test_rvv_partial_solve_wit_6_pure', 'test_rvv_partial_solve_wit_15_pure']:
        setup += 'left; '
    if re.fullmatch(r'test_rvv_partial_solve_wit_\d+',name) and f'Definition {name}_aux' in goal:
        setup += f'intro Hpure; unfold {name}_aux; '
    body = ('Proof. '+setup+'pre_process; try unfold UndefStructPredvfloat32m8_t, '
                    'UndefStructPredvint32m8_t, UndefStructPredvbool4_t; '
                    'cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *; '
                    'csimpl; entailer!; rewrite ?Z.sub_diag in *; '
                    'rewrite ?Z.rem_0_l, ?Z.quot_0_l in *; '
                    'try change (4 <> 0)%Z; try lia; try (apply Z.quot_pos; lia); '
                    'try (apply FloatArray.undef_full_split_to_undef_full; lia). Qed.\n')
    selected = {'test_rvv_entail_wit_1':'initial', 'test_rvv_return_wit_2':'return_zero',
                'test_rvv_partial_solve_wit_6':'load6', 'test_rvv_partial_solve_wit_15':'load15',
                'test_rvv_entail_wit_2':'step', 'test_rvv_return_wit_1':'tail'}
    if name in selected:
        body = (MANUAL/(selected[name]+'.v.inc')).read_text().replace('@N@',str(args.vlen//4))
    path.write_text(preamble+'\nFrom C14 Require Import RvvLists RvvMemory.\n'+
                    f'Lemma proof_of_{name} : {name}.\n'+body)
    command = ['timeout','300','prlimit','--as=17179869184','--',str(ENV),
               *flags,*extra,str(path)]
    t = time.monotonic()
    p = subprocess.run(command, capture_output=True, text=True)
    log = out/f'VC{index:03}.log'
    log.write_text(p.stdout+p.stderr)
    # A separate Require-only module avoids imported short names in Print Assumptions.
    # Do not expand the allowlist with aliases: check the actual qualified constants.
    audit_command = None
    audit_rc = None
    audit_text = ''
    if p.returncode == 0:
        audit = out/f'Assumptions{index:03}.v'
        qualified = f'C14VC{args.vlen}.{path.stem}'
        audit.write_text(f'Require {qualified}.\nPrint Assumptions {qualified}.proof_of_{name}.\n')
        audit_command = ['timeout','300','prlimit','--as=17179869184','--',str(ENV),
                         *flags,*extra,str(audit)]
        checked = subprocess.run(audit_command, capture_output=True, text=True)
        audit_rc = checked.returncode
        audit_text = checked.stdout+checked.stderr
        (out/f'Assumptions{index:03}.log').write_text(audit_text)
    assumptions = set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',audit_text,re.M))-{'Axioms'}
    unknown = sorted(assumptions-allowed)
    return dict(name=name, module=path.stem, argv=command, rc=p.returncode,
                passed=p.returncode==0 and audit_rc==0 and not unknown,
                assumption_argv=audit_command, assumption_rc=audit_rc,
                unknown_assumptions=unknown,
                seconds=time.monotonic()-t, log=str(log))


with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    results = list(pool.map(one, enumerate(names)))
passed = sum(r['passed'] for r in results)
status = dict(argv=[sys.executable,*sys.argv],jobs=args.jobs,vlen=args.vlen,
              goal=str(unit/'qcp/kernel_goal.v'),total=len(names),proved=passed,
              partial=True,body_partial=passed!=len(names),passed=False,whole_kernel_verified=False,
              commands=results,seconds=time.monotonic()-started,rc=3)
if passed==len(names):
    header = 'From C14Rvv'+str(args.vlen)+' Require Import kernel_goal.\n'
    imports = 'From C14VC'+str(args.vlen)+' Require Import '+' '.join(r['module'] for r in results)+'.\n'
    text = header+imports+'From C14Strategies Require Import c14_array_strategy_proof.\nModule Checked : VC_Correct.\nInclude c14_array_strategy_proof.\n'
    text += '\n'.join('Include '+r['module']+'.' for r in results)
    text += '\nEnd Checked.\n'
    (out/'Final.v').write_text(text)
    command=['timeout','900','prlimit','--as=17179869184','--',str(ENV),*flags,*extra,str(out/'Final.v')]
    p=subprocess.run(command,capture_output=True,text=True)
    (out/'Final.log').write_text(p.stdout+p.stderr)
    qualified=f'C14VC{args.vlen}.Final'
    audittext=f'Require {qualified}.\n'
    audittext+='\n'.join('Print Assumptions '+qualified+'.Checked.proof_of_'+r['name']+'.' for r in results)+'\n'
    audittext+='\n'.join(f'Print Assumptions {qualified}.Checked.c14_array_strategy{i}_correctness.' for i in range(1,12))+'\n'
    (out/'FinalAssumptions.v').write_text(audittext)
    auditcmd=['timeout','900','prlimit','--as=17179869184','--',str(ENV),*flags,*extra,str(out/'FinalAssumptions.v')]
    audit=subprocess.run(auditcmd,capture_output=True,text=True) if p.returncode==0 else None
    auditout=(audit.stdout+audit.stderr) if audit else ''
    (out/'FinalAssumptions.log').write_text(auditout)
    unknown=(set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',auditout,re.M))-{'Axioms'})-allowed
    blocks=auditout.count('Axioms:')+auditout.count('Closed under the global context')
    status['final']={'argv':command,'rc':p.returncode,'assumption_argv':auditcmd,
                     'assumption_rc':audit.returncode if audit else None,
                     'assumption_blocks':blocks,'unknown_assumptions':sorted(unknown)}
    status['rvv_body_verified']=p.returncode==0 and audit is not None and audit.returncode==0 and not unknown and blocks==len(names)+11
    # This is still a partial overall E1 run (NEON/bridge/spec are separate).
status['seconds']=time.monotonic()-started
(out/'status.json').write_text(json.dumps(status,indent=2)+'\n')
print(json.dumps({k:status[k] for k in ['vlen','total','proved','seconds','rc']}),flush=True)
sys.exit(status['rc'])
