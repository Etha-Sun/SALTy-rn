"""Symbolic diagnosis of the inherited modular rebasing domain; no native run.
This proves a negative slice theorem, not the B kernel or two defined executions.
"""
from pathlib import Path
import json
import re
import shutil
import subprocess
import time


def run(pkg, rd, ledger, model_run):
    pkg, rd, model_run = Path(pkg), Path(rd), Path(model_run)
    assert not rd.exists() or not any(rd.iterdir())
    rd.mkdir(parents=True, exist_ok=True)
    p = ledger['pinned_tools']
    s = dict(scope='symbolic_address_domain_diagnosis_only', partial=True,
             whole_kernel_verified=False, native_memory_experiment=False,
             diagnosis_verified=False, commands=[])

    def execute(label, cmd):
        cmd = list(map(str, cmd)); t = time.monotonic()
        with (rd/(label+'.stdout')).open('w') as out, (rd/(label+'.stderr')).open('w') as err:
            try:
                q = subprocess.run(cmd, cwd=rd, stdout=out, stderr=err, timeout=120)
                rc = q.returncode
            except subprocess.TimeoutExpired:
                rc = 124
        s['commands'].append(dict(label=label, argv=cmd, cwd=str(rd), returncode=rc,
            timeout_seconds=120, seconds=time.monotonic()-t))
        assert rc == 0, label+': '+(rd/(label+'.stderr')).read_text()[-1500:]

    try:
        a = re.sub(r'\s+', '', (pkg/'impl/f32-maxpool.A-neon.c').read_text())
        b = re.sub(r'\s+', '', (pkg/'impl/f32-maxpool.Bopt-rvv.c').read_text())
        assert '(uintptr_t)i0+input_offset' in a
        assert 'i0_base+total_byte_offset' in b
        d = rd/'AddressDomain'; d.mkdir()
        shutil.copyfile(pkg/'proof/address_domain.c', rd/'address_domain.c')
        execute('qcp', [p['env_exec']['path'], 'qcp', '--arch=64', '--endian=little',
            '--no-float-finite-vc', '--no-exec-info', '--input-file='+str(rd/'address_domain.c'),
            '--coq-output-dir='+str(d), '--coq-logic-path=AddressDomain'])
        goal = (d/'address_domain_goal.v').read_text()
        assert 'unsigned_last_nbits ((p_pre + delta_pre )) (64)' in goal
        assert 'p_pre + (delta_pre * sizeof(CHAR))' in goal
        flags = json.loads(Path(p['coq_flags']['path']).read_text())['flags']
        for n in ['NeonLib', 'VektoRvv', 'MaxPool']:
            flags += ['-Q', str(model_run/n), n]
        flags += ['-Q', str(d), 'AddressDomain']
        shutil.copyfile(pkg/'proof/Address/Facts.v', d/'Facts.v')
        for n in ['address_domain_goal', 'Facts']:
            execute(n, [p['env_exec']['path'], p['prlimit']['path'], '--as=34359738368',
                '--', *flags, d/(n+'.v')])
        log = (rd/'Facts.stdout').read_text()
        assert 'addr_of_arrow_field_inv' not in log
        allow = [x.split('#')[0].strip() for x in (pkg/'proof/assumptions-allowlist.txt').read_text().splitlines()]
        axioms = set(re.findall(r'^([A-Za-z_][\w.]*)\s*:', log, re.M))-{'Axioms'}
        assert not [n for n in axioms if not any(a and (n==a or a.endswith('.'+n)) for a in allow)]
        s.update(diagnosis_verified=True, assumptions=sorted(axioms),
            A_generated_address_VC_proved=True, B_generated_address_VC_refuted=True,
            inherited_geometry_admits_witness=True,
            witness=dict(pointer=16384, delta=18446744073709547520,
                         modulo_sum=12288, raw_sum=18446744073709563904),
            interpretation='Requires address-domain ruling; not a native kernel output counterexample.')
        return s
    finally:
        (rd/'status.json').write_text(json.dumps(s, ensure_ascii=False, indent=2)+'\n')
