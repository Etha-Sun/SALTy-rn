"""Fresh v1.5 strategy proof and symbolic output-state coverage checks.
No native memory-range experiment is run. These are small C slices, not kernels.
"""
from pathlib import Path
import hashlib
import json
import re
import shutil
import subprocess
import time


def run(pkg, rd, ledger):
    pkg, rd = Path(pkg), Path(rd)
    assert not rd.exists() or not any(rd.iterdir())
    rd.mkdir(parents=True, exist_ok=True)
    lib = Path(ledger['library']['path']) / 'neon'
    pins = ledger['pinned_tools']
    state = dict(scope='symbolic_output_tail_slices_only', whole_kernel_verified=False,
                 commands=[], defined_prefix_load_generated=False,
                 strategy_proof_compiled=False, mixed_state_covered=False)

    def execute(label, cmd, expected=0):
        start = time.monotonic()
        try:
            p = subprocess.run(list(map(str, cmd)), cwd=rd, capture_output=True,
                               text=True, timeout=120)
            rc, out, err = p.returncode, p.stdout, p.stderr
        except subprocess.TimeoutExpired as e:
            rc = 124
            out, err = (e.stdout or b'').decode(), (e.stderr or b'').decode()
        (rd / (label + '.stdout')).write_text(out)
        (rd / (label + '.stderr')).write_text(err)
        state['commands'].append(dict(label=label, argv=list(map(str, cmd)),
            cwd=str(rd), returncode=rc, expected_returncode=expected,
            seconds=time.monotonic()-start, timeout_seconds=120))
        assert rc == expected, label + ': ' + (out+err)[-2000:]
        return out+err

    try:
        for item in pins.values():
            assert hashlib.sha256(Path(item['path']).read_bytes()).hexdigest() == item['sha256']
        for name, h in ledger['library']['files'].items():
            assert hashlib.sha256((lib.parent/name).read_bytes()).hexdigest() == h
        st, so, nl, unit = [rd / n for n in ['strategies', 'strategy_coq', 'NeonLib', 'OutputTail']]
        for d in [st, so, nl, unit]: d.mkdir()
        for name in ['neon_array.strategies', 'neon_array_def.h']:
            shutil.copyfile(lib/'strategies'/name, st/name)
            shutil.copyfile(lib/'strategies'/name, rd/name)
        shutil.copyfile(lib/'strategies/neon_array_strategy_proof.v', so/'neon_array_strategy_proof.v')
        execute('strategy-generate', [pins['StrategyCheck']['path'], '--arch=64',
            '--endian=little', '--no-exec-info', '--input-file='+str(st/'neon_array.strategies'),
            '--coq-output-dir='+str(so), '--coq-logic-path=neon_array'])
        flags = json.loads(Path(pins['coq_flags']['path']).read_text())['flags']
        flags += ['-Q', str(nl), 'NeonLib', '-R', str(so), 'neon_array', '-Q', str(unit), 'OutputTail']
        def coq(label, src):
            return execute(label, [pins['env_exec']['path'], pins['prlimit']['path'],
                '--as=34359738368', '--', *flags, src])
        for name in ['NeonLib', 'NeonLibFacts', 'NeonLibLengths']:
            shutil.copyfile(lib/(name+'.v'), nl/(name+'.v'))
            coq(name, nl/(name+'.v'))
        coq('strategy-goal', so/'neon_array_strategy_goal.v')
        coq('strategy-proof', so/'neon_array_strategy_proof.v')
        state['strategy_proof_compiled'] = True
        shutil.copyfile(pkg/'proof/Tail/Model.v', unit/'Model.v')
        coq('Model', unit/'Model.v')
        shutil.copyfile(pkg/'proof/Tail/MixedViews.v', unit/'MixedViews.v')
        coq('MixedViews', unit/'MixedViews.v')
        for tag, source, rc in [('tail', 'output_tail_contract.c', 0),
                                ('mixed', 'output_mixed_contract.c', 0)]:
            execute(tag+'-preprocess', [pins['gcc']['path'], '-E', '-P', '-CC', '-nostdinc',
                '-I', lib, pkg/'proof'/source, '-o', rd/(tag+'.c')])
            od=rd/(tag+'-goals'); od.mkdir()
            msg=execute(tag+'-qcp', [pins['env_exec']['path'], 'qcp', '--arch=64',
                '--endian=little', '--no-float-finite-vc', '--no-exec-info',
                '--input-file='+str(rd/(tag+'.c')), '--coq-output-dir='+str(od),
                '--coq-logic-path=OutputTail', '-slp', st, 'neon_array'], rc)
            if tag == 'tail':
                state['defined_prefix_load_generated'] = True
                shutil.copyfile(od/'tail_goal.v', unit/'tail_goal.v')
                coq('tail-goal', unit/'tail_goal.v')
                state['defined_prefix_goals_typechecked'] = True
            else:
                shutil.copyfile(od/'mixed_goal.v', unit/'mixed_goal.v')
                coq('mixed-goal', unit/'mixed_goal.v')
                state['mixed_state_generated'] = True
            cls = 'Checked' if tag == 'tail' else 'MixedChecked'
            shutil.copyfile(pkg/'proof/Tail'/(cls+'.v'), unit/(cls+'.v'))
            log=coq(tag+'-Checked', unit/(cls+'.v'))
            interface=(unit/(tag+'_goal.v')).read_text().split('Module Type VC_Correct.',1)[1]
            fields=re.findall(r'Axiom (proof_of_\w+) : (\w+)\.',interface)
            proved=re.findall(r'Lemma (proof_of_\w+) : (\w+)\.',(unit/(cls+'.v')).read_text())
            assert fields==proved
            assert 'addr_of_arrow_field_inv' not in log
            allow=[x.split('#')[0].strip() for x in (pkg/'proof/assumptions-allowlist.txt').read_text().splitlines()]
            assumptions=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',log,re.M))-{'Axioms'}
            assert not [n for n in assumptions if not any(a and (n==a or a.endswith('.'+n)) for a in allow)]
            state[tag+'_VC_Correct_fields']=len(fields)
            state[tag+'_assumptions']=sorted(assumptions)
        state['defined_prefix_slice_VC_Correct_fields']=state['tail_VC_Correct_fields']
        state['mixed_state_covered']=True
        state['analysis_checks_passed'] = True
        return state
    finally:
        (rd/'status.json').write_text(json.dumps(state,ensure_ascii=False,indent=2)+'\n')


if __name__ == '__main__':
    import argparse
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs', type=int, default=32)
    ap.add_argument('--run-dir', type=Path, required=True)
    a=ap.parse_args(); assert a.jobs==32
    pkg=Path(__file__).resolve().parents[1]
    result=run(pkg,a.run_dir.resolve(),__import__('paths').ledger(pkg))
    print(json.dumps({k:v for k,v in result.items() if k!='commands'},ensure_ascii=False))
    raise SystemExit(3)
