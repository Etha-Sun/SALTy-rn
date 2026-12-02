#!/usr/bin/env python3
"""gen_bridge.py <s8|u8> <outdir> [spec.c]  -- bridge unit of one element type: bridge_model_<S>.h, <S> strategies, bridge_<S>.c

bridge_<S>.c = contracts of the two kernels (same text as in the kernel units) + comparator (with proved body)
               + cex_<S> (program-level counterexample for lo > hi) + equivalent_<S> copied verbatim from spec.c."""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from contracts_lib import kernel_contract, kernel_signature, params_of  # noqa: E402

S = sys.argv[1]
out = Path(sys.argv[2])
spec_path = Path(sys.argv[3]) if len(sys.argv) > 3 else Path(__file__).resolve().parents[2] / 'spec.c'
out.mkdir(parents=True, exist_ok=True)
CT, ARR, LO, HI, PI = params_of(S)
EL = 'int8_t' if S == 's8' else 'uint8_t'
BO = 'b8s_out' if S == 's8' else 'b8u_out'
spec = spec_path.read_text()

# ---- model header: spec.c preamble (everything before the first function) + extra Extern names
preamble = spec[spec.index('/*@ Import'):spec.index('int equivalent_s8')]
extern = re.search(r'/\*@ Extern Coq (.*?) \*/', preamble, re.S)
entries = [e.strip() for e in re.findall(r'\(([^()]*)\)', extern.group(1))]
extra = ['a_out : Z -> Z -> Z -> list Z -> Z -> list Z',
         BO + ' : Z -> Z -> Z -> list Z -> Z -> list Z',
         'cmp_ret : list Z -> list Z -> Z',
         'outputs_differ : list Z -> list Z -> Prop',
         'sublist : {A} -> Z -> Z -> list A -> list A',
         'Znth : {A} -> Z -> list A -> A -> A']
new_extern = '/*@ Extern Coq ' + '\n               '.join('(' + e + ')' for e in entries + extra) + ' */'
preamble = preamble.replace(extern.group(0), new_extern)
preamble = preamble.replace('/*@ Import Coq Require Import VektoSpec.Observation */', '/*@ Import Coq Require Import VektoSpec.Observation */\n/*@ Import Coq Require Import VclampSpec.BridgeSpec */')
(out / f'bridge_model_{S}.h').write_text(
    f'#ifndef VCLAMP_BRIDGE_{S.upper()}_MODEL_H\n#define VCLAMP_BRIDGE_{S.upper()}_MODEL_H\n' + preamble +
    f'/*@ include strategies "bytes_{S}.strategies" */\n#endif\n')

# ---- strategies: the byte-array strategy set of the NEON units, relinked to the bridge model header
st = Path(__file__).resolve().parents[2] / 'contracts' / 'neon' / f'bytes_{S}.strategies'
(out / f'bytes_{S}.strategies').write_text(st.read_text().replace(f'#include "model_{S}.h"', f'#include "bridge_model_{S}.h"', 1))

equivalent = spec[spec.index(f'int equivalent_{S}('):]
if S == 's8':
    equivalent = equivalent[:equivalent.index('int equivalent_u8')]
equivalent = equivalent.rstrip() + '\n'

res = f'''ARRPRE'''
RES_IN = f'{ARR}::full(input, batch + 15, L) * {ARR}::undef_full(out_neon, batch) * {ARR}::undef_full(out_avx2, batch) *\n            store(&(params->scalar.min), {PI}, lo) * store(&(params->scalar.max), {PI}, hi)'

text = f'''#include "bridge_model_{S}.h"

{kernel_signature(S, 'neon')}
{kernel_contract(S, 'a_out')};

{kernel_signature(S, 'avx2')}
{kernel_contract(S, BO)};

int compare_outputs_{S}(const {EL}* left, const {EL}* right, size_t n)
/*@ With (X : list Z) (Y : list Z)
    Require 0 <= n && n <= 9223372036854775807 && Zlength(X) == n && Zlength(Y) == n &&
            {ARR}::full(left, n, X) * {ARR}::full(right, n, Y)
    Ensure __return == cmp_ret(X, Y) &&
           {ARR}::full(left@pre, n@pre, X) * {ARR}::full(right@pre, n@pre, Y) */
{{
  size_t i;
  i = 0;
  /*@ Inv Assert 0 <= i && i <= n && n == n@pre && left == left@pre && right == right@pre && Zlength(X) == n && Zlength(Y) == n &&
        sublist(0, i, X) == sublist(0, i, Y) &&
        {ARR}::full(left, n, X) * {ARR}::full(right, n, Y) */
  while (i < n) {{
    if (left[i] != right[i]) {{
      return 0;
    }}
    i = i + 1;
  }}
  return 1;
}}

'''
CEXB = '64' if S == 's8' else '1'
LOR, HIR = ('-128 <= hi && hi < lo && lo <= 127', '') if S == 's8' else ('0 <= hi && hi < lo && lo <= 255', '')
text += f'''/* counterexample program for lo > hi (the original domain): the comparator reports a difference */
int cex_{S}(size_t batch, const {EL}* input, {EL}* out_neon, {EL}* out_avx2,
            const struct xnn_{S}_minmax_params* params)
/*@ With (L : list Z) (lo : Z) (hi : Z)
    Require batch == {CEXB} && input != 0 && out_neon != 0 && out_avx2 != 0 && params != 0 &&
            {LOR} &&
            {RES_IN}
    Ensure exists (X : list Z) (Y : list Z), __return == 0 && outputs_differ(X, Y) &&
           {ARR}::full(input@pre, batch@pre + 15, L) * {ARR}::full(out_neon@pre, batch@pre, X) *
           {ARR}::full(out_avx2@pre, batch@pre, Y) *
           store(&(params@pre->scalar.min), {PI}, lo) * store(&(params@pre->scalar.max), {PI}, hi) */
{{
  xnn_{S}_vclamp_ukernel__neon_u64(batch, input, out_neon, params);
  xnn_{S}_vclamp_ukernel__avx2_u128(batch, input, out_avx2, params);
  return compare_outputs_{S}(out_neon, out_avx2, batch);
}}

'''
text += equivalent
(out / f'bridge_{S}.c').write_text(text)
print('wrote', out)
