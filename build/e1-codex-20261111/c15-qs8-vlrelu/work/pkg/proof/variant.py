"""Apply only the recorded BOPT-004 semantic patch; no fuzz or offsets."""
import difflib
from pathlib import Path
import re
import subprocess


def variant(pkg, out, ledger):
    pkg=Path(pkg).resolve(); out=Path(out).resolve()
    out.mkdir(parents=True,exist_ok=False)
    a=(pkg/'impl/qs8-vlrelu.Bopt-rvv.c').read_text(); b=a
    for what in ('positive_multiplier','negative_multiplier'):
        old=f'(int16_t) params->scalar.{what}'
        assert b.count(old)==1
        b=b.replace(old,f'(int16_t) (-params->scalar.{what})')
    pattern=r'(?m)^(\s*)(vacc_[cnf]) = __riscv_vsll_vx_i16m8\(\2, 7, (vl_[cn])\);$'
    def rev(m):
        return f'{m[1]}{m[2]} = __riscv_vrsub_vx_i16m8({m[2]}, 0, {m[3]});\n'+m[0]
    b,count=re.subn(pattern,rev,b)
    assert count==4
    expected=''.join(difflib.unified_diff(a.splitlines(True),b.splitlines(True),
        fromfile='a/impl/qs8-vlrelu.Bopt-rvv.c',tofile='b/variants/qs8-vlrelu.Bopt_fixed-rvv.c'))
    patch=pkg/'variants/Bopt_fixed-BOPT-004.patch'
    assert patch.read_text()==expected
    argv=[ledger['tools']['patch']['path'],'--fuzz=0','--batch','-p1','-i',str(patch),
          '--output',str(out/'fixed.c'),str(pkg/'impl/qs8-vlrelu.Bopt-rvv.c')]
    r=subprocess.run(argv,capture_output=True,text=True,timeout=30)
    (out/'patch.log').write_text(r.stdout+r.stderr)
    import json
    (out/'commands.json').write_text(json.dumps([dict(argv=argv,rc=r.returncode)],indent=2)+'\n')
    assert r.returncode==0,r.stdout+r.stderr
    assert not re.search(r'fuzz|offset',r.stdout+r.stderr,re.I)
    assert (out/'fixed.c').read_text()==b
    assert (out/'fixed.c').read_bytes()==(pkg/'variants/qs8-vlrelu.Bopt_fixed-rvv.c').read_bytes()
    return dict(passed=True,semantic_change='BOPT-004',tag='VEKTO-V-候选',patch_changes=6)
