#!/usr/bin/env python3
"""Independent work while v1.3 is pending: exact A_fixed identity, count proof,
small original-body replay and native count-prefix probe. Never a kernel proof.
Standalone completed partial work returns 3, any failed check returns 1.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

WORK = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(WORK / 'cex'))
from cases import cases, protocol
from run import TOOLS, REPO, PINS, sha


def check(run, jobs):
    run = run.resolve()
    if jobs != 32 or WORK not in run.parents:
        raise ValueError('Require --jobs 32 and a run directory inside work/')
    if run.exists() and any(run.iterdir()):
        raise ValueError('Run directory must be empty')
    run.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(run / 'zig-global'),
               ZIG_LOCAL_CACHE_DIR=str(run / 'zig-local'))
    status = dict(scope='size_t_variant_and_count_component_only',
        started_utc=datetime.now(timezone.utc).isoformat(), entrypoint_argv=[sys.executable, *sys.argv],
        jobs=jobs, commands=[], partial=True, passed=False, whole_kernel_verified=False,
        component_checks_passed=False, large_K_whole_kernel_executed=False,
        source_sha256=PINS, qcp_run=False, Bopt_fixed_available=False)

    def execute(label, command, cwd=WORK, stdin=b'', timeout=120):
        start = time.monotonic()
        d = dict(label=label, argv=[str(x) for x in command], cwd=str(cwd), timeout_seconds=timeout)
        try:
            p = subprocess.run(d['argv'], cwd=cwd, env=env, input=stdin,
                               capture_output=True, timeout=timeout)
            d['returncode'] = p.returncode
            stdout, stderr = p.stdout, p.stderr
        except subprocess.TimeoutExpired as e:
            d['returncode'] = 124
            stdout, stderr = e.stdout or b'', e.stderr or b''
        d['seconds'] = time.monotonic() - start
        (run / (label + '.stdout')).write_bytes(stdout)
        (run / (label + '.stderr')).write_bytes(stderr)
        status['commands'].append(d)
        if d['returncode'] != 0:
            raise RuntimeError('%s rc=%s: %s' % (label, d['returncode'], (stderr + stdout)[-2500:].decode(errors='replace')))
        return stdout

    try:
        for name, digest in PINS.items():
            assert sha(WORK / name) == digest
        proof=WORK/'proof' if (WORK/'proof').is_dir() else WORK/'pkg/proof'
        sys.path.insert(0,str(proof))
        from approved_variant import check_a
        assert check_a(WORK)
        status['user_signed_alpha_patch_hash_and_fuzz_zero']=True
        assert (WORK / 'count/variant_harness.c').read_text() == (WORK / 'cex/harness.c').read_text().replace(
            '#include "../impl/f32-maxpool.A-neon.c"', '#include "../variants/f32-maxpool.A_fixed-neon.c"', 1)
        status['exact_size_t_saturating_loop_change'] = True
        sources = ['variants/f32-maxpool.A_fixed-neon.c', 'variants/A_fixed-size_t.patch', 'variants/A_fixed-qcp007-alpha.approved.patch',
                   'count/variant_harness.c', 'count/prefix.c', 'count/Count64.v', 'count/UnsignedCount.v', 'count/run.py']
        status['component_sha256'] = {n: sha(WORK / n) for n in sources}
        lock = json.loads((WORK / 'cex/tools.json').read_text())['sha256']
        tools = dict(zig=TOOLS / 'ziglang/zig', a7=TOOLS / 'qemu-aarch64-static',
                     a11=TOOLS / 'qemu-11.1.3-dl/x/usr/bin/qemu-aarch64',
                     r7=TOOLS / 'qemu-riscv64-static',
                     r11=TOOLS / 'qemu-11.1.3-dl/x/usr/bin/qemu-riscv64')
        assert all(sha(p) == lock[k] for k, p in tools.items())
        status['tool_sha256'] = {k: sha(p) for k, p in tools.items()}
        env_exec = REPO / '.local/qcp/env-exec.sh'
        coqflags = REPO / '.local/qcp/runtime/coq-flags.json'
        flags = json.loads(coqflags.read_text())['flags']
        coqc = REPO / '.local/qcp/coq-8.20.1/bin/coqc'
        integers = REPO / '.local/qcp/QCP-V2.1.4/Rocq/compcert_lib/Integers.v'
        status['coq_environment_sha256'] = {str(p): sha(p) for p in (env_exec, coqflags, coqc, integers, integers.with_suffix('.vo'))}
        execute('coq-version', [env_exec, 'coqc', '--version'])
        proof = run / 'proof'
        proof.mkdir()
        shutil.copyfile(WORK / 'count/Count64.v', proof / 'Count64.v')
        shutil.copyfile(WORK / 'count/UnsignedCount.v', proof / 'UnsignedCount.v')
        prlimit = Path(shutil.which('prlimit')).resolve()
        status['prlimit_sha256'] = sha(prlimit)
        common = ['-std=c11', '-static', '-fno-fast-math', '-ffp-contract=off', '-Wall', '-Wextra']
        tasks = []
        for opt in ('O0', 'O2'):
            exe = run / ('A-fixed-' + opt + '.elf')
            tasks.append(('compile-fixed-' + opt, [tools['zig'], 'cc', '-target', 'aarch64-linux-musl',
                *common, '-' + opt, '-DTEST_NEON', WORK / 'count/variant_harness.c', '-o', exe], WORK))
        for side, target in [('A', 'aarch64-linux-musl'), ('B', 'riscv64-linux-musl')]:
            tasks.append(('compile-prefix-' + side, [tools['zig'], 'cc', '-target', target, *common, '-O2',
                WORK / 'count/prefix.c', '-o', run / ('prefix-' + side + '.elf')], WORK))
        tasks.append(('coqc-count', [env_exec, prlimit, '--as=34359738368', '--', *flags, '-time', 'Count64.v'], proof))
        tasks.append(('coqc-unsigned-count', [env_exec, prlimit, '--as=34359738368', '--', *flags, '-time', 'UnsignedCount.v'], proof))
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            compiled = list(pool.map(lambda t: execute(*t), tasks))
        log = (run / 'coqc-count.stdout').read_text()
        assert log.count('Closed under the global context') == 9 and 'Axioms:' not in log, log[-2500:]
        ulog=(run/'coqc-unsigned-count.stdout').read_text()
        assert ulog.count('Closed under the global context')==7 and 'Axioms:' not in ulog
        status['count_theorems_closed'] = 16
        status['unsigned_count_theorems_closed'] = 7
        status['count_assumptions'] = []
        status['coq_memory_limit_bytes'] = 34359738368
        ds = cases()
        stdin = protocol(ds).encode()
        expected = json.loads((WORK / 'cex/expected.json').read_text())
        want = expected['results']['A-O2-q7'].encode()
        status['original_expected_sha256'] = sha(WORK / 'cex/expected.json')
        results = {}
        for opt in ('O0', 'O2'):
            for q in ('a7', 'a11'):
                label = 'fixed-' + opt + '-' + q
                actual = execute(label, [tools[q], run / ('A-fixed-' + opt + '.elf')], stdin=stdin)
                assert actual == want, label + ': A_fixed small-case results differ from original A'
                results[label] = len(actual.splitlines())
        status['small_cases_per_config'] = len(ds)
        status['small_case_configurations'] = results
        ks = [0, 1, 9, 10, 2147483647, 2147483648, 2147483657, 2147549184, 4294967306]
        stdin = ''.join(str(k) + '\n' for k in ks).encode()
        prefix = {}
        for q in ('a7', 'a11', 'r7', 'r11'):
            side = 'A' if q.startswith('a') else 'B'
            raw = execute('prefix-' + q, [tools[q], run / ('prefix-' + side + '.elf')], stdin=stdin)
            prefix[q] = [json.loads(line) for line in raw.splitlines()]
        assert all(rows == prefix['a7'] for rows in prefix.values())
        for k, row in zip(ks, prefix['a7']):
            narrowed = (k + 2147483648) % 4294967296 - 2147483648
            mathematical = narrowed - 9
            defined = -2147483648 <= mathematical <= 2147483647
            assert row == dict(K=k, cast32=narrowed, subtraction32_defined=defined,
                original_init=mathematical if defined else None, original_enters=mathematical > 0 if defined else None,
                cast64=k, fixed_init=max(0,k - 9), fixed_enters=k - 9 > 0)
        big = next(r for r in prefix['a7'] if r['K'] == 2147549184)
        assert big['original_init'] == -2147418121 and not big['original_enters']
        assert big['fixed_init'] == 2147549175 and big['fixed_enters']
        (run / 'prefix-results.json').write_text(json.dumps(prefix, indent=2) + '\n')
        status.update(component_checks_passed=True, standalone_exit_code=3,
                      prefix_rows=9, prefix_configs=4, prefix_large_witness=big)
        return status
    except BaseException as e:
        status.update(error=repr(e), standalone_exit_code=1)
        raise
    finally:
        status['finished_utc'] = datetime.now(timezone.utc).isoformat()
        status['commands'].sort(key=lambda d: d['label'])
        (run / 'status.json').write_text(json.dumps(status, indent=2) + '\n')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--jobs', type=int, default=32)
    p.add_argument('--run-dir', required=True, type=Path)
    args = p.parse_args()
    try:
        s = check(args.run_dir, args.jobs)
        print('Count component passed: 16 closed theorems, 167 cases x 4 A_fixed configs, 9 prefixes x 4 configs. Whole proof incomplete -> rc=3.')
    except Exception as e:
        print('FAILED:', str(e))
        raise SystemExit(1)
    raise SystemExit(3)
