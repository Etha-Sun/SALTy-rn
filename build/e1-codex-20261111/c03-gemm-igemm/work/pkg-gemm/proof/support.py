#!/usr/bin/env python3
"""Compile source-only support models with dependency order; never full success."""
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

PKG = Path(__file__).resolve().parents[1]


def strip_comments(text):
    output, depth, i = [], 0, 0
    while i < len(text):
        if text[i:i+2] == '(*':
            depth += 1
            i += 2
        elif depth and text[i:i+2] == '*)':
            depth -= 1
            i += 2
        else:
            output.append(text[i] if not depth or text[i] == '\n' else ' ')
            i += 1
    assert depth == 0
    return ''.join(output)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--run-dir', type=Path, required=True)
    ap.add_argument('--jobs', type=int, default=32)
    args = ap.parse_args()
    assert args.jobs == 32
    rd = args.run_dir.resolve()
    rd.mkdir(parents=True, exist_ok=False)
    (rd / 'status.json').write_text(json.dumps(dict(argv=[sys.executable, *sys.argv],
        rc=1, partial=True, formal_complete=False, passed=False, stage='preparation')) + '\n')
    config = json.loads((PKG / 'environment.json').read_text())
    flags = config['coq_flags']
    prefix = ['/usr/bin/prlimit', '--as=17179869184', '--',
              '/usr/bin/timeout', '--kill-after=10', '240', config['env_exec'], *flags]
    groups = {'NeonLib': PKG / 'vendor/intrinsics-v1.6.6/neon',
              'VektoRvv': PKG / 'vendor/intrinsics-v1.6.6/rvv',
              'C03Bridge': PKG / 'proof/bridge',
              'C03Gemm': PKG / 'proof/coq/C03Gemm',
              'C03Conditions': PKG / 'proof'}
    modules = {
        'NeonLib.NeonLib': [],
        'NeonLib.NeonLibFacts': ['NeonLib.NeonLib'],
        'VektoRvv.RvvModel': [],
        'VektoRvv.RvvNan': ['VektoRvv.RvvModel'],
        'C03Bridge.DomainAudit': ['NeonLib.NeonLib', 'VektoRvv.RvvModel'],
        'C03Bridge.FloatOrder': ['VektoRvv.RvvNan'],
        'C03Bridge.RepairBridge': ['VektoRvv.RvvNan'],
        'C03Bridge.FloatOrderChecked': ['C03Bridge.FloatOrder'],
        'C03Bridge.ClampBridge': ['C03Bridge.FloatOrderChecked', 'C03Bridge.RepairBridge', 'NeonLib.NeonLib'],
        'C03Bridge.FmaBridge': ['C03Bridge.ClampBridge', 'C03Bridge.DomainAudit'],
        'C03Bridge.RvvAccBridge': ['C03Bridge.FmaBridge'],
        'C03Bridge.ClampObsBridge': ['C03Bridge.RvvAccBridge'],
        'C03Gemm.GemmModel': ['C03Bridge.ClampObsBridge', 'NeonLib.NeonLibFacts'],
        'C03Conditions.Conditions': ['C03Gemm.GemmModel'],
        'C03Conditions.ZeroSkip': ['C03Conditions.Conditions'],
    }
    paths = []
    for group in groups:
        (rd / group).mkdir()
        paths.extend(['-Q', str(rd / group), group])
    sources = {}
    for module in modules:
        group, name = module.split('.')
        src = groups[group] / (name + '.v')
        text = src.read_text()
        assert not re.search(r'\bAdmitted\.|\bAbort\.|\btimeout\s+\d+|addr_of_arrow_field_inv', strip_comments(text))
        dest = rd / group / src.name
        shutil.copyfile(src, dest)
        sources[module] = hashlib.sha256(src.read_bytes()).hexdigest()
    allow = {line.split('#', 1)[0].strip() for line in
             (PKG / 'proof/assumptions-allowlist.txt').read_text().splitlines()}
    allow.discard('')
    state = dict(rc=3, partial=True, formal_complete=False, passed=False,
                 scope='numerical support only; original C bodies not verified',
                 jobs=32, memory_bytes_per_process=17179869184,
                 configured_aggregate_memory_bytes=32 * 17179869184,
                 source_sha256=sources, commands=[], compiled=[], failed=[], audits=[])
    start = time.monotonic()
    pending, done, failed, active = set(modules), set(), set(), {}

    def command(cmd, label):
        tick = time.monotonic()
        try:
            result = subprocess.run(cmd, cwd=rd, capture_output=True, text=True, timeout=270)
            rc, output = result.returncode, result.stdout + result.stderr
        except subprocess.TimeoutExpired as exc:
            rc = 124
            output = (exc.stdout or b'').decode(errors='replace') + (exc.stderr or b'').decode(errors='replace')
        (rd / (label + '.log')).write_text(output)
        return dict(argv=cmd, cwd=str(rd), rc=rc, seconds=time.monotonic() - tick,
                    log=label + '.log', outer_timeout_seconds=240)

    def save():
        state.update(compiled=sorted(done), failed=sorted(failed), pending=sorted(pending),
                     seconds=time.monotonic() - start)
        (rd / 'status.json').write_text(json.dumps(state, indent=2) + '\n')

    with cf.ThreadPoolExecutor(max_workers=32) as pool:
        while pending or active:
            blocked = {m for m in pending if set(modules[m]) & failed}
            failed |= blocked
            pending -= blocked
            ready = sorted(m for m in pending if set(modules[m]) <= done)
            for module in ready[:32 - len(active)]:
                group, name = module.split('.')
                cmd = prefix + paths + [str(rd / group / (name + '.v'))]
                active[pool.submit(command, cmd, module)] = module
                pending.remove(module)
            if not active:
                assert not pending, 'dependency cycle'
                break
            finished, _ = cf.wait(active, timeout=20, return_when=cf.FIRST_COMPLETED)
            for future in finished:
                module = active.pop(future)
                result = future.result()
                state['commands'].append(result)
                (done if result['rc'] == 0 else failed).add(module)
            save()
        # Query outside each source's local Import context, as in W22.
        for module in sorted(done):
            group, name = module.split('.')
            text = (rd / group / (name + '.v')).read_text()
            targets = re.findall(r'^Print Assumptions (.+)\.$', text, re.M)
            if not targets:
                continue
            probe = rd / (module.replace('.', '_') + '_Audit.v')
            probe.write_text(f'Require Import {module}.\nSet Printing All.\n' +
                             ''.join(f'Print Assumptions {module}.{t}.\n' for t in targets))
            result = command(prefix + paths + [str(probe)], module + '_Audit')
            state['commands'].append(result)
            log = (rd / result['log']).read_text()
            names = {m.group(1) for line in log.splitlines()
                     if (m := re.match(r'^(\S+)\s*:', line)) and not line.startswith('Axioms')}
            count = log.count('Axioms:') + log.count('Closed under the global context')
            valid = result['rc'] == 0 and count == len(targets) and not names - allow
            valid = valid and 'addr_of_arrow_field_inv' not in log
            state['audits'].append(dict(module=module, targets=len(targets),
                                        passed=valid, axioms=sorted(names)))
            if not valid:
                failed.add(module + ':assumptions')
    state['support_passed'] = not failed and len(done) == len(modules)
    if not state['support_passed']:
        state['rc'] = 1
    save()
    print('support_passed=' + str(state['support_passed']) + '; full experiment remains partial')
    return state['rc']


if __name__ == '__main__':
    sys.exit(main())
