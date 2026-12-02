#!/usr/bin/env python3
import json
j=json.load(open('intrinsics-counts.json'))
vs=list(j)
L=["# Intrinsic contract library: size and growth\n",
"Source: `build/e2e3-workers-20261106/intrinsics-v1*/<isa>/*.h` (read-only), counted by `count_intrinsics.py` (raw output `intrinsics-counts.json`).",
"Unit: a named contract function declaration (`void qcp_*/qcpo_*/qcp_p_*(...) /*@ Require ... Ensure ... */;`, or `Q6_*`/NEON wrapper names) found at top level of the ISA headers. RVV is counted on the VLEN=256 header set only; the VLEN=128 and VLEN=512 header sets are generated from the same generator and carry the same number of names, so the RVV column is per VLEN, not x3. `common` = XNNPACK helper contracts (e.g. floor/unaligned helpers) shared by all ISAs. Not counted: Coq model files, strategies, aliases (`*_aliases.h`), baseline-*/ snapshots.",
"Caveats: this is a declaration count, not a count of distinct hardware instructions (type/LMUL/memory-view variants count separately, e.g. `_i8m2` and `_u8m2`, `qcp_copy_*` struct copies); counts by regex, cross-checked with `ops.json` (x86 v1.7.6: grep 147 vs ops.json 116 entries; RVV 340 ops in `rvv_ops.json` at its baseline vs 340 counted at v1.7.0).\n"]
last=vs[-1]
r=j[last]
L.append(f"## Latest version: {last}\n")
L.append("| ISA | contracts (declared) | note |\n|---|---|---|")
tot=0
for isa,note in(('x86','SSE/AVX/AVX2/FMA3 + struct copies + named wrappers'),('neon','AArch64 NEON incl. wrappers'),('rvv','per VLEN (128/256/512 identical counts); LMUL/SEW variants separate'),('hvx','HVX 128B incl. xnn_* wrapper contracts'),('common','shared helpers')):
    L.append(f"| {isa.upper()} | {r[isa]['declared']} | {note} |"); tot+=r[isa]['declared']
L.append(f"| total (RVV counted once) | {tot} | |\n")
L.append("## Growth across versions\n")
L.append("| version | x86 | NEON | RVV (per VLEN) | HVX | common | total | delta total |\n|---|---|---|---|---|---|---|---|")
prev=None
for v in vs:
    r=j[v]; t=sum(r[i]['declared'] for i in('x86','neon','rvv','hvx','common'))
    d='' if prev is None else f"{t-prev:+d}"
    L.append(f"| {v.replace('intrinsics-','')} | "+" | ".join(str(r[i]['declared']) for i in('x86','neon','rvv','hvx','common'))+f" | {t} | {d} |"); prev=t
L.append("""
## Provenance of growth
Established from the published README files: v1.7.0 is titled "E2 additions" (base v1.6.6, nothing existing changed; library maintainer w40, requests from w33-w39); v1.7.6 only adds `qcpo_vld1_u8_mixed` (NEON). v1 is the initial unified library (w30 x86, w31 NEON, w32 RVV+HVX). The reasons for the intermediate jumps (v1.1, v1.6, v1.7.4) were not extracted: NR. Which experiment (E1/E2/E3) caused each addition is therefore NR except v1.7.0-v1.7.3 (E2 requests, per w40 brief) and v1.7.6.
Each contract is paired with a named Coq model function and a differential test (QEMU/native) per COMMON-RULES; difftest case counts per version are in the per-version README (not tabulated).
""")
open('intrinsics-library.md','w').write('\n'.join(L))
