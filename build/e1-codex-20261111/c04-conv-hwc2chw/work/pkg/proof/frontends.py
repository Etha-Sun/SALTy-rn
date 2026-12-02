"""Replay the approved rule tool; no QCP body-proof credit."""
from pathlib import Path
import json, os, re, subprocess, time

PKG = Path(__file__).resolve().parents[1]
from paths import ROOT, external
LIB = ROOT/'build/e2e3-workers-20261106/intrinsics-v1.6.6'
TOOL = PKG/'tools/rvv_ptr_lower'


def execute(command, rd, label, seconds=180):
    wrapped = ['/usr/bin/prlimit','--as=68719476736','--core=0:0','--',
               '/usr/bin/timeout',str(seconds),*map(str,command)]
    t = time.monotonic()
    p = subprocess.run(wrapped,cwd=ROOT,capture_output=True,text=True,timeout=seconds+15,
                       env=dict(os.environ,RVV_PTR_LOWER_REPO=str(ROOT)))
    (rd/(label+'.stdout')).write_text(p.stdout)
    (rd/(label+'.stderr')).write_text(p.stderr)
    record = dict(argv=wrapped,cwd=str(ROOT),rc=p.returncode,seconds=round(time.monotonic()-t,3))
    (rd/(label+'.command.json')).write_text(json.dumps(record,indent=2)+'\n')
    return record


def run(run_dir):
    rd=Path(run_dir);rd.mkdir(parents=True)
    original=(PKG/'impl/f32-conv-hwc2chw.A-neon.c').read_bytes()
    prelude=(PKG/'proof/frontend/neon.prelude.h.in').read_text().replace('@LIB@',str(LIB)).encode()
    (rd/'neon.source.c').write_bytes(prelude+original)
    assert (rd/'neon.source.c').read_bytes()[len(prelude):] == original
    commands=[['gcc','-E','-P','-CC','-x','c',rd/'neon.source.c','-o',rd/'neon.c'],
              ['python3',TOOL/'rvv_ptr_lower.py',rd/'neon.c','--isa','neon','--preprocessed',
               '--config',TOOL/'config-neon-xc.json','--out-dir',rd/'neon'],
              ['python3',TOOL/'rvv_ptr_lower.py',PKG/'impl/f32-conv-hwc2chw.Bopt-rvv.c',
               '--out-dir',rd/'rvv']]
    records=[]
    for i,cmd in enumerate(commands):
        rec=execute(cmd,rd,'frontend-'+str(i));records.append(rec)
        assert rec['rc']==0, 'frontend failed: '+str(i)
    coverage={}
    for side,glob,header in [('neon','*.normalized.c',LIB/'neon/neon_contracts.h'),
                              ('rvv','*.lowered.c',LIB/'rvv/rvv_contracts_vlen128.h')]:
        text=next((rd/side).glob(glob)).read_text()
        calls=sorted(set(re.findall(r'\b(qcp\w+)\s*\(',text)))
        shared=header.read_text()
        assert calls and all(re.search(r'\b'+n+r'\s*\(',shared) for n in calls)
        coverage[side]=dict(declarations_present=calls,ordinary_helper_closure_proved=False)
    return dict(commands=records,scope='rule replay and declaration coverage only',coverage=coverage)

