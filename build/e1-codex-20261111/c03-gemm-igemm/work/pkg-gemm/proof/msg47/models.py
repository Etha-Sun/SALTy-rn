#!/usr/bin/env python3
"""Build current model dependencies and both strategy interfaces from source."""
import argparse
import concurrent.futures as cf
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from support import strip_comments

P = Path(__file__).resolve().parents[2]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--run-dir', type=Path, required=True)
    ap.add_argument('--jobs', type=int, default=32)
    ap.add_argument('--resume', action='store_true')
    a = ap.parse_args()
    assert a.jobs in [8,32]
    d = a.run_dir.resolve()
    previous=None
    attempt=''
    if a.resume:
        previous=json.loads((d/'status.json').read_text())
        number=1
        while (d/f'status.before-resume-{number}.json').exists():number+=1
        shutil.copyfile(d/'status.json',d/f'status.before-resume-{number}.json')
        attempt=f'resume{number}_'
    else:
        d.mkdir(parents=True, exist_ok=False)
    env = json.loads((P / 'environment.json').read_text())
    flags = ['/usr/bin/prlimit', '--as=34359738368', '--', '/usr/bin/timeout',
             '--kill-after=10', '240', env['env_exec'], *env['coq_flags']]
    sources = {}
    def add(group, files):
        for f in files:
            module = group + '.' + f.stem if group else f.stem
            folder = group or 'Root'
            dest = d / folder / f.name
            dest.parent.mkdir(parents=True, exist_ok=True)
            if not dest.exists() or dest.read_bytes()!=f.read_bytes():
                if dest.exists():shutil.copyfile(dest,d/(attempt+group.replace('.','_')+'_'+f.name+'.before'))
                shutil.copyfile(f, dest)
            sources[module] = dict(source=str(dest.relative_to(d)),
                sha256=hashlib.sha256(f.read_bytes()).hexdigest(), group=group)
    lib = P / 'vendor/intrinsics-v1.6.6'
    add('NeonLib', [lib / 'neon' / (n + '.v') for n in ['NeonLib', 'NeonLibFacts', 'NeonLibLengths']])
    add('VektoRvv', [lib / 'rvv' / (n + '.v') for n in ['RvvModel', 'RvvNan', 'RvvArray']])
    add('C03Bridge', sorted((P / 'proof/bridge').glob('*.v')))
    add('C03Conditions', [P / 'proof/Conditions.v', P / 'proof/ZeroSkip.v'])
    for group in ['C03Gemm', 'C03GemmGeometry', 'FloatIndirect', 'Root']:
        add('' if group == 'Root' else group, sorted((P / 'proof/coq' / group).glob('*.v')))
    paths = []
    for group in sorted({e['group'] for e in sources.values()}):
        paths += ['-Q', str(d / (group or 'Root')), group]
    for m, entry in sources.items():
        text = strip_comments((d / entry['source']).read_text())
        assert not re.search(r'\bAdmitted\.|\bAbort\.|\btimeout\s+\d+|addr_of_arrow_field_inv', text), m
        deps = set()
        for prefix, names in re.findall(r'From\s+([\w.]+)\s+Require\s+(?:Import|Export)\s+([\w\s]+)\.', text):
            deps |= {prefix + '.' + name for name in names.split()} & sources.keys()
        for names in re.findall(r'(?<!From )Require\s+(?:Import|Export)\s+([\w\s]+)\.', text):
            deps |= set(names.split()) & sources.keys()
        entry['dependencies'] = sorted(deps - {m})
    state = dict(argv=[sys.executable, *sys.argv], jobs=a.jobs, rc=3, partial=True,
        formal_complete=False, manual_patch_unsigned=False, modules=sources,
        commands=[], failed=[], compiled=[], strategy_checks=[], audits=[])
    cached=set()
    if previous:
        cached={m for m in previous['compiled'] if m in sources and
                previous['modules'][m]['sha256']==sources[m]['sha256'] and
                (d/sources[m]['source']).with_suffix('.vo').exists()}
        while True:
            valid={m for m in cached if set(sources[m]['dependencies'])<=cached}
            if valid==cached:break
            cached=valid
    state['reused_compiled']=sorted(cached)
    begin = time.monotonic()
    def run(cmd, label, limit=270):
        tick = time.monotonic()
        try:
            r = subprocess.run(cmd, cwd=d, capture_output=True, text=True, timeout=limit)
            rc, output = r.returncode, r.stdout + r.stderr
        except subprocess.TimeoutExpired as exc:
            rc = 124
            output = (exc.stdout or b'').decode(errors='replace') + (exc.stderr or b'').decode(errors='replace')
        (d / (attempt+label + '.log')).write_text(output)
        return dict(argv=cmd, rc=rc, seconds=time.monotonic()-tick, log=attempt+label+'.log')
    def save():
        state['seconds'] = time.monotonic()-begin
        (d / 'status.json').write_text(json.dumps(state, indent=2)+'\n')
    left, done, failed, active = set(sources)-cached, set(cached), set(), {}
    with cf.ThreadPoolExecutor(max_workers=a.jobs) as pool:
        while left or active:
            blocked = {m for m in left if set(sources[m]['dependencies']) & failed}
            left -= blocked
            failed |= blocked
            ready = sorted(m for m in left if set(sources[m]['dependencies']) <= done)
            for m in ready[:a.jobs-len(active)]:
                left.remove(m)
                active[pool.submit(run, flags+paths+[str(d/sources[m]['source'])], m)] = m
            if not active:
                assert not left, ('cycle', left)
                break
            complete, _ = cf.wait(active, timeout=20, return_when=cf.FIRST_COMPLETED)
            for f in complete:
                m=active.pop(f);r=f.result();state['commands'].append(r)
                (done if r['rc']==0 else failed).add(m)
            state.update(compiled=sorted(done),failed=sorted(failed));save()
    allow = {line.split('#',1)[0].strip() for line in (P/'proof/assumptions-allowlist.txt').read_text().splitlines()}
    def audit(group, file, mapping):
        targets=re.findall(r'^Print Assumptions (.+)\.$',file.read_text(),re.M)
        if not targets and group=='neon_array':
            targets=re.findall(r'^Lemma (neon_array_strategy\d+_correctness)\s*:',file.read_text(),re.M)
            assert len(targets)==10
        if not targets:return
        probe=d/(group.replace('.','_')+'_'+file.stem+'_Assumptions.v')
        module=(group+'.' if group else '')+file.stem
        probe.write_text('Require Import '+module+'.\nSet Printing All.\n'+''.join('Print Assumptions '+module+'.'+t+'.\n' for t in targets))
        r=run(flags+paths+mapping+[str(probe)],probe.stem);state['commands'].append(r)
        log=(d/r['log']).read_text()
        names={x.group(1) for line in log.splitlines() if (x:=re.match(r'^(\S+)\s*:',line)) and not line.startswith('Axioms')}
        # Exported QCP namespaces can shorten an existing Parameter's name.
        # Verify conversion to the exact allowed constant before normalizing it.
        aliases={}
        for name in names-allow:
            matches=[q for q in allow if q.endswith('.'+name)]
            if len(matches)==1:aliases[name]=matches[0]
        if aliases:
            identity=d/(probe.stem+'_Names.v')
            identity.write_text('Require Import '+module+'.\n'+''.join(
                'Check (eq_refl '+short+' : '+short+' = '+qualified+').\n'
                for short,qualified in sorted(aliases.items())))
            check=run(flags+paths+mapping+[str(identity)],identity.stem)
            state['commands'].append(check);assert check['rc']==0,aliases
            names={aliases.get(name,name) for name in names}
        valid=r['rc']==0 and log.count('Axioms:')+log.count('Closed under the global context')==len(targets) and not names-allow
        state['audits'].append(dict(module=module,targets=len(targets),passed=valid,axioms=sorted(names),verified_name_aliases=aliases))
        assert valid,(module,names-allow)
    try:
        assert not failed, failed
        # StrategyCheck emits interface goals, never trusted proof axioms.
        for name, source, group in [('neon_array',lib/'neon/strategies','neon_array'),
                                    ('exact_array',P/'proof/strategies','C03Memory')]:
            target=d/group;target.mkdir(exist_ok=True)
            r=run(['/usr/bin/timeout','--kill-after=10','120',env['env_exec'],'StrategyCheck',
                '--arch=64','--endian=little','--no-exec-info','--input-file='+str(source/(name+'.strategies')),
                '--coq-output-dir='+str(target),'--coq-logic-path='+group],name+'_generate',150)
            state['commands'].append(r);assert r['rc']==0
            shutil.copyfile(source/(name+'_strategy_proof.v'),target/(name+'_strategy_proof.v'))
            mapping=['-Q',str(target),group]
            for file in [name+'_strategy_goal.v',name+'_strategy_proof.v']:
                r=run(flags+paths+mapping+[str(target/file)],name+'_'+file)
                state['commands'].append(r);assert r['rc']==0,r
            audit(group,target/(name+'_strategy_proof.v'),mapping)
            state['strategy_checks'].append(dict(name=name,group=group,passed=True));save()
        # Query only additional model targets; basic numerical supports were already
        # independently audited by the standard support runner.
        for m in sorted(done):
            if sources[m]['group'] in ['C03Gemm','C03GemmGeometry','FloatIndirect','']:
                audit(sources[m]['group'],d/sources[m]['source'],[]);save()
        state['models_passed']=True
    except Exception as exc:
        state.update(rc=1,error=repr(exc),models_passed=False)
    save();print('models_passed',state.get('models_passed'),'failed',state['failed']);return state['rc']


if __name__ == '__main__':
    sys.exit(main())
