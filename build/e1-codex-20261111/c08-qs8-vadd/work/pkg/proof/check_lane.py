#!/usr/bin/env python3
"""Fresh compile of shared models + concrete numerical counterexample, no C proof claim."""
import argparse
from assumptions import audit
from coq_pool import slot
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

WORK = Path(__file__).resolve().parents[1]
ROOT = Path('/srv/home/yuechunsun/tools/lean')
LIB = ROOT / 'build/e2e3-workers-20261106/intrinsics-v1.6'


def main():
    p = argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument('--jobs', default=32, type=int)
    p.add_argument('--run-dir', required=True, type=Path)
    args = p.parse_args()
    rd = args.run_dir.resolve()
    if rd.exists() and any(rd.iterdir()):
        p.error('run directory must be empty')
    rd.mkdir(parents=True, exist_ok=True)
    flags = json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
    flags += ['-Q', str(rd/'neon'), 'NeonLib', '-Q', str(rd/'rvv'), 'VektoRvv', '-Q', str(rd/'case'), 'C08']
    records = []
    start = time.monotonic()
    st = dict(argv=[sys.executable,*sys.argv], cwd=os.getcwd(), jobs=args.jobs,
              c_kernel_proved=False, finished=False, commands=records, rc=None, input_sha256={})
    files = [(LIB/'neon/NeonLib.v', rd/'neon/NeonLib.v'),
             (LIB/'rvv/RvvModel.v', rd/'rvv/RvvModel.v'),
             (WORK/'proof/Counterexample.v', rd/'case/Counterexample.v'),
             (LIB/'neon/NeonLibFacts.v', rd/'neon/NeonLibFacts.v'),
             (WORK/'proof/FixedBridge.v', rd/'case/FixedBridge.v'),
             (WORK/'proof/Qs8Spec.v', rd/'case/Qs8Spec.v'),
             (WORK/'proof/Qs8Neon.v', rd/'case/Qs8Neon.v'),
             (WORK/'proof/ByteBridge.v', rd/'case/ByteBridge.v'),
             (WORK/'proof/RvvChunk.v', rd/'case/RvvChunk.v'),
             (WORK/'proof/Qs8NeonFacts.v', rd/'case/Qs8NeonFacts.v'),
             (WORK/'proof/NeonTail.v',rd/'case/NeonTail.v'),
             (WORK/'proof/HeapReflect.v',rd/'case/HeapReflect.v'),
             (WORK/'proof/Witness.v',rd/'case/Witness.v')]
    for src,dst in files:
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src,dst)
        st['input_sha256'][str(src)] = hashlib.sha256(src.read_bytes()).hexdigest()
    def save():
        (rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
    save()
    def compile_one(file):
        name = file.stem
        cmd = ['timeout','1800','prlimit','--as=34359738368','--',
               str(ROOT/'.local/qcp/env-exec.sh'), *flags, str(file)]
        t = time.monotonic()
        r = None
        with slot():r = subprocess.run(cmd, cwd=rd, capture_output=True, text=True, timeout=1810)
        out = r.stdout+r.stderr
        (rd/(name+'.log')).write_text(out)
        records.append(dict(argv=cmd, rc=r.returncode, seconds=round(time.monotonic()-t,3)))
        if r.returncode:
            raise RuntimeError(name+': '+out[-1600:])
        return out
    try:
        with ThreadPoolExecutor(max_workers=args.jobs) as ex:
            list(ex.map(compile_one, [files[0][1], files[1][1]]))
        compile_one(files[3][1])
        with ThreadPoolExecutor(max_workers=args.jobs) as ex:
            outputs=list(ex.map(compile_one,[files[2][1],files[4][1]]))
        with ThreadPoolExecutor(max_workers=args.jobs) as ex:
            list(ex.map(compile_one,[files[5][1],files[6][1],files[7][1]]))
        outputs.append(compile_one(files[8][1]))
        outputs.append(compile_one(files[9][1]))
        with ThreadPoolExecutor(max_workers=args.jobs) as ex:
            additional=list(ex.map(compile_one,[files[10][1],files[11][1],files[12][1]]))
        outputs.extend([additional[0],additional[2]])
        st['heap_helpers_assumptions']=audit(additional[1],2)
        out='\n'.join(outputs)
        assert out.count('Closed under the global context') == 35, out
        assert 'Axioms:' not in out, out
        for src,dst in files:
            assert hashlib.sha256(src.read_bytes()).hexdigest() == st['input_sha256'][str(src)]
        st.update(finished=True, rc=0, numerical_counterexample_checked=True,
                  seconds=round(time.monotonic()-start,3))
        print('Fresh models + 4 counterexample + 6 repair arithmetic + 6 RVV block + 17 NEON arithmetic/block/tail + 2 witness theorems PASS')
    except Exception as e:
        st.update(finished=True, rc=1, error=repr(e), seconds=round(time.monotonic()-start,3))
        print(repr(e), file=sys.stderr)
    save()
    return st['rc']


if __name__ == '__main__':
    raise SystemExit(main())
