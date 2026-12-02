#!/usr/bin/env python3
"""QCP unit of spec.c::equivalent: prelude + spec.c with the include of proof/bridge/bridge.c expanded verbatim.
usage: equiv_unit.py <package dir> <outdir>   (writes <outdir>/equiv.c)"""
import sys
from pathlib import Path

pkg, out = Path(sys.argv[1]), Path(sys.argv[2])
out.mkdir(parents=True, exist_ok=True)
spec = (pkg / 'spec.c').read_text()
bridge = (pkg / 'proof/bridge/bridge.c').read_text()
assert spec.count('#include "proof/bridge/bridge.c"\n') == 1
spec = spec.replace('#include "proof/bridge/bridge.c"\n', bridge)
prelude = ('typedef unsigned long long size_t;\ntypedef unsigned int uint32_t;\n'
           '/*@ Import Coq Require Import UnpoolSpec.UnpoolSpec */\n')
(out / 'equiv.c').write_text(prelude + spec)
