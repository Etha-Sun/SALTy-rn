#!/usr/bin/env python3
"""Prepare MSG43 cursor-unit annotations; full QCP execution is supervisor-only."""
from pathlib import Path
import hashlib,json,sys
P=Path(__file__).resolve().parents[1]
M=json.loads((P/'proof/gemm-cursor-generation-targets.json').read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert all(sha(P/f)==h for f,h in M['files'].items())
assert '--vl-context'in sys.argv and '--do-while-normalise'in sys.argv
if '--execute'in sys.argv:
    assert '--supervisor-long'in sys.argv
    assert '--memory-gib'in sys.argv and sys.argv[sys.argv.index('--memory-gib')+1]=='192'
src=P/'proof/prepare_rvv_units.py';text=src.read_text()
changes=[('from rvv_functional import build','from rvv_functional_cursor import build'),
 ('proof/gemm-vl-context-generation-targets.json','proof/gemm-cursor-generation-targets.json'),
 ('choices=[64],default=64','choices=[64,192],default=64'),
 ("'--as=68719476736'","'--as='+str(a.memory_gib*1024**3)"),
 ('C03GemmRvv','C03GemmCursorRvv')]
for old,new in changes:
    assert text.count(old)==1,(old,text.count(old))
    text=text.replace(old,new)
sys.path.insert(0,str(src.parent))
exec(compile(text,str(src),'exec'),{'__name__':'__main__','__file__':str(src)})
