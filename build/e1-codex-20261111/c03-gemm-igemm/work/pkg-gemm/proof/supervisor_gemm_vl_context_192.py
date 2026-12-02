#!/usr/bin/env python3
"""Supervisor-only MSG-41 QCP wrapper with the real requested address-space limit."""
import sys
from pathlib import Path
src=Path(__file__).resolve().with_name('prepare_rvv_units.py')
text=src.read_text()
assert text.count('choices=[64],default=64')==1
assert text.count("'--as=68719476736'")==1
text=text.replace('choices=[64],default=64','choices=[64,192],default=64')
text=text.replace("'--as=68719476736'","'--as='+str(a.memory_gib*1024**3)")
assert '--supervisor-long'in sys.argv and '--vl-context'in sys.argv
sys.path.insert(0,str(src.parent));sys.argv[0]=str(src)
exec(compile(text,str(src),'exec'),{'__name__':'__main__','__file__':str(src)})
