#!/usr/bin/env python3
"""Name/contract coverage only; this is not a source-level call-closure proof."""
import hashlib
import json
from pathlib import Path
import re
import gen_rvv


def run(out):
    pkg=gen_rvv.PKG;lib=gen_rvv.LIB
    records=[]
    sides=[('neon','A-neon','normalized'),('rvv','Bopt-rvv','lowered'),('fixed','Bopt_fixed-rvv','lowered')]
    for side,name,suffix in sides:
        source=pkg/f'proof/lowered-{side}/x32-packw-gemm-goi.{name}.{suffix}.c'
        text=source.read_text()
        # Restrict to tool/intrinsic names; C runtime asserts are covered separately.
        calls=sorted(set(re.findall(r'\b((?:qcp_p_|qcp_copy_|qcpo_|__riscv_)\w+)\s*\(',text)))
        headers=['neon/neon_contracts.h'] if side=='neon' else [f'rvv/rvv_contracts_vlen{v}.h' for v in (128,256,512)]
        for call in calls:
            coverage={h:bool(re.search(r'\b'+re.escape(call)+r'\s*\(', (lib/h).read_text())) for h in headers}
            assert all(coverage.values()),(call,coverage)
            records.append(dict(side=side,call=call,headers=coverage))
    result=dict(library_version='1.6.6',scope='declaration-name coverage, not a call-closure proof',records=records,
                header_sha256={str(x.relative_to(lib)):hashlib.sha256(x.read_bytes()).hexdigest() for x in [lib/'SHA256SUMS',lib/'neon/neon_contracts.h',*[lib/f'rvv/rvv_contracts_vlen{v}.h' for v in (128,256,512)]]})
    Path(out).write_text(json.dumps(result,indent=2)+'\n')
    return result
if __name__=='__main__':
    import sys
    run(sys.argv[1])
