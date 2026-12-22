#!/usr/bin/env python3
"""Negative control (NOT a gate): mutate the library model, recompile it, and re-run the Coq side of the differential test against the
hardware outputs of an earlier check_hvx.py run (--dev-reuse-hw).  Every mutation must make at least one differential group fail.
usage: negctl.py --run-dir <hvx-run dir of a finished check_hvx.py run> --out <empty dir>"""
import argparse, json, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[5]
ENV = REPO / '.local/qcp/env-exec.sh'
FLAGS = json.loads((REPO / '.local/qcp/runtime/coq-flags.json').read_text())['flags']

MUTANTS = {
    'vlut32_oddhalf_bit2': ('HvxModel.v', 'Z.land (Z.shiftr rt 1) 1', 'Z.land (Z.shiftr rt 2) 1'),
    'vror_mask_63': ('HvxModel.v', 'Znth (Z.land (k + rt) 127) vu 0', 'Znth (Z.land (k + rt) 63) vu 0'),
    'vshuff_skip_offset_64': ('HvxModel.v', '[1; 2; 4; 8; 16; 32; 64]', '[1; 2; 4; 8; 16; 32]'),
    'vstu_n_plus_1': ('HvxModel.v', 'sublist 0 n V', 'sublist 0 (n + 1) V'),
    'splat_byte_order': ('HvxModel.v', 'u32_byte x (i mod 4))', 'u32_byte x (3 - i mod 4))'),
    'align_down_64': ('HvxModel.v', ':= a - a mod 128.', ':= a - a mod 64.'),
    'load_f32_idx_off_by_one': ('HvxMem.v', 'bits32 (Znth (idx + j) L (of32 0))', 'bits32 (Znth (idx + j + 1) L (of32 0))'),
}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--run-dir', required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--only', default=None)
    a = ap.parse_args()
    run, out = Path(a.run_dir).resolve(), Path(a.out).resolve()
    res = {}
    for name, (f, old, new) in MUTANTS.items():
        if a.only and name not in a.only.split(','):
            continue
        d = out / name
        (d / 'lib').mkdir(parents=True, exist_ok=True)
        for p in (run / 'src/hvxlib').glob('*.v'):
            if p.name in ('Assumptions.v',):
                continue
            (d / 'lib' / p.name).write_text(p.read_text())
        t = (d / 'lib' / f).read_text()
        assert old in t, (name, old)
        (d / 'lib' / f).write_text(t.replace(old, new, 1))
        base = FLAGS + ['-Q', str(d / 'lib'), 'HvxLib']
        ok = True
        for n in ('HvxModel', 'HvxMem'):
            r = subprocess.run([str(ENV)] + base[1:] + [str(d / 'lib' / (n + '.v'))], capture_output=True, text=True, cwd=d / 'lib')
            ok &= r.returncode == 0
        if not ok:
            res[name] = 'mutant does not compile (a library lemma depends on the mutated definition: detected by the proofs, not by the difftest)'
            continue
        r = subprocess.run([sys.executable, '-I', str(HERE / 'difftest/run_difftest.py'), '--run-dir', str(d), '--lib-coq-dir', str(d / 'lib'),
                            '--jobs', '32', '--hw', 'qemu7.2-v67', '--dev-reuse-hw', str(run / 'difftest')], capture_output=True, text=True)
        s = json.loads((d / 'difftest/summary.json').read_text())
        res[name] = dict(rc=r.returncode, failed_groups=s.get('failed_groups'), detected=bool(s.get('failed_groups')))
        print(name, res[name], flush=True)
    (out / 'negctl.json').write_text(json.dumps(res, indent=1))
    sys.exit(0 if all((isinstance(v, dict) and v['detected']) or (isinstance(v, str) and v.startswith('mutant does not compile')) for v in res.values()) else 1)


main()
