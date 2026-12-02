#!/usr/bin/env python3
"""Build a declaration-only parse context and lower the unmodified NEON source.
No intrinsic contract is defined here; all proof contracts must come from v1.6.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

WORK = Path(__file__).resolve().parents[1]
ROOT = Path('/srv/home/yuechunsun/tools/lean')
LIB = ROOT/'build/e2e3-workers-20261106/intrinsics-v1.6'


def main():
    p = argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument('--out-dir', required=True, type=Path)
    a = p.parse_args()
    out = a.out_dir.resolve()
    out.mkdir(parents=True, exist_ok=True)
    source = WORK/'impl/qs8-vadd-minmax.A-neon.c'
    old = WORK/'proof/neon_prototypes.h'
    # Only plain prototypes (not the historical flat-lane types or old contracts).
    decls = [line for line in old.read_text().splitlines()
             if re.fullmatch(r'(?:void|\w+_t) v\w+\([^{};]*\);', line)]
    assert len(decls) == 30, len(decls)
    micro = (ROOT/'benchmark/XNNPACK/src/xnnpack/microparams.h').read_text()
    params = re.search(r'struct xnn_qs8_add_minmax_params \{.*?\n\};', micro, re.S).group()
    context = ('#include "'+str(LIB/'neon/neon_types.h')+'"\n'
               '#define NULL 0\n#define XNN_OOB_READS\n'
               '#define XNN_UNLIKELY(x) (x)\n#define XNN_LIKELY(x) (x)\n'
               'void qcp_assert(int x);\n#define assert(x) qcp_assert(x)\n' +
               params+'\n'+'\n'.join(decls)+'\n')
    unit = context+source.read_text()
    assert unit.endswith(source.read_text())
    (out/'unit.c').write_text(unit)
    commands = [
        ['gcc','-E','-P','-CC','-nostdinc',str(out/'unit.c'),'-o',str(out/'unit.i')],
        ['python3','-I',str(WORK/'tools/rvv_ptr_lower/rvv_ptr_lower.py'),str(out/'unit.i'),
         '--isa','neon','--preprocessed','--config',str(WORK/'tools/rvv_ptr_lower/config-neon-xc.json'),
         '--entry','test_neon','--out-dir',str(out)]]
    records = []
    for i,cmd in enumerate(commands):
        r = subprocess.run(cmd,capture_output=True,text=True,timeout=600,
                           env=dict(os.environ,RVV_PTR_LOWER_REPO=str(ROOT)))
        (out/f'command-{i}.log').write_text(r.stdout+r.stderr)
        records.append(dict(argv=cmd,rc=r.returncode))
        if r.returncode:
            print((r.stdout+r.stderr)[-2000:])
            break
    (out/'driver-status.json').write_text(json.dumps(dict(commands=records,
        source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
        library_types_sha256=hashlib.sha256((LIB/'neon/neon_types.h').read_bytes()).hexdigest(),
        historical_prototypes_sha256=hashlib.sha256(old.read_bytes()).hexdigest(),
        qcp_proved=False),indent=2)+'\n')
    if r.returncode == 0:
        normalized = (out/'unit.normalized.c').read_text()
        body = normalized[normalized.index('void test_neon('):]
        # The rule tool R25 leaves only this function. Selecting it changes no C token.
        assert body.count('void test_neon(') == 1
        (out/'unit.kernel.c').write_text(body)
    return r.returncode


if __name__ == '__main__':
    raise SystemExit(main())
