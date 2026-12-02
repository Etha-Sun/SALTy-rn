#!/usr/bin/env python3
"""Append-only v1.7.4 provider generation. The table is rvv_ops_v174.json.
The v1.7.3 generator is evaluated without its command-line driver; all old contracts remain literal baseline bytes.
"""
import json, re, sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
src=(HERE/'gen_rvv.py').read_text()
assert src.endswith('\nmain()\n')
g={'__file__':str(HERE/'gen_rvv.py')}
exec(compile(src[:-len('\nmain()\n')],str(HERE/'gen_rvv.py'),'exec'),g)
OPS=json.loads((HERE/'rvv_ops_v174.json').read_text())['ops']
def special(n,e,vlen):
 s=e['spec']; sig=e['signature'];ps=g['parse_sig'](sig)[2]
 _,dp,N=g['reg_info'](ps[0]['ctype'],vlen)
 if s['shape']=='mulmu':
  return sig+f'''
/*@ With (M : list Z) (A : list Z)
    Require qcp_a1 == qcp_a2 && 0 <= qcp_a4 && qcp_a4 <= {N} &&
      UCharArray::full(qcp_a0->s, {N}, M) * UIntArray::full(qcp_a2->s, {N}, A) * UIntArray::undef_full(qcp_r->s, {N})
    Ensure exists T, Zlength(T) == {N} - qcp_a4@pre &&
      UCharArray::full(qcp_a0@pre->s, {N}, M) * UIntArray::full(qcp_a2@pre->s, {N}, A) *
      UIntArray::full(qcp_r@pre->s, {N}, app(rv_vfmul_mu_list(qcp_a4@pre, M, A, bits32(qcp_a3@pre)), T)) */;
'''
 if s['shape']=='wtu':
  _,sp,NS=g['reg_info'](ps[3]['ctype'],vlen)
  return sig+f'''
/*@ With (A : list Z) (B : list Z)
    Require qcp_a0 == qcp_a1 && 0 <= qcp_a3 && qcp_a3 <= {N} &&
      {dp}::undef_full(qcp_r->s, {N}) * {dp}::full(qcp_a1->s, {N}, A) * {sp}::full(qcp_a2->s, {NS}, B)
    Ensure {dp}::full(qcp_a1@pre->s, {N}, A) * {sp}::full(qcp_a2@pre->s, {NS}, B) *
      {dp}::full(qcp_r@pre->s, {N}, rv_vwadd16_tu_list(qcp_a3@pre, A, B)) */;
'''
 if s['shape']=='sumred':
  _,sp,NS=g['reg_info'](ps[1]['ctype'],vlen)
  # vl=0 performs no write, including lane 0. No seed copy is promised.
  return sig+f'''
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= {NS} &&
      {dp}::undef_full(qcp_r->s, {N}) * {sp}::full(qcp_a0->s, {NS}, A) * {dp}::full(qcp_a1->s, {N}, B)
    Ensure {sp}::full(qcp_a0@pre->s, {NS}, A) * {dp}::full(qcp_a1@pre->s, {N}, B) *
      ((qcp_a2@pre == 0 && {dp}::undef_full(qcp_r@pre->s, {N})) ||
       (exists T, 0 < qcp_a2@pre && Zlength(T) == {N} - 1 &&
        {dp}::full(qcp_r@pre->s, {N}, cons({s['fn']}(qcp_a2@pre, A, Znth(0, B, 0)), T)))) */;
'''
 raise ValueError(n)
def generate(out):
 out=Path(out);out.mkdir(parents=True,exist_ok=True)
 sigs={n:e['signature'] for n,e in OPS.items()};g['SIGS']=sigs
 coq={}
 for n,e in OPS.items():
  sh=e['spec']['shape'];fn=e['spec'].get('fn')
  r= g['coq_sig_of'](n,e['spec']) if sh not in ('mulmu','wtu','sumred') else (fn,{'mulmu':'Z -> list Z -> list Z -> Z -> list Z','wtu':'Z -> list Z -> list Z -> list Z','sumred':'Z -> list Z -> Z -> Z'}[sh])
  if r:coq[r[0]]=r[1]
 for v in (128,256,512):
  old=(ROOT/f'baseline-v173/rvv/rvv_contracts_vlen{v}.h').read_bytes()
  text='\n/* v1.7.4 additive providers. Generated from rvv_ops_v174.json. */\n'
  text+='/*@ Extern Coq '+'\n'.join(f'({f} : {s})' for f,s in sorted(coq.items()))+' */\n'
  known=set(re.findall(rb'typedef struct (\w+)',old))
  types=set()
  for sig in sigs.values():
   for p in g['parse_sig'](sig)[2]:
    if g['is_reg'](p['ctype']):types.add(p['ctype'])
  for ty in sorted(types):
   if ty.encode() not in known:
    c,p,N=g['reg_info'](ty,v);text+=f'typedef struct {ty} {{ {c} s[{N}]; }} {ty};\n'
  for n,e in sorted(OPS.items()):
   ret,_,ps=g['parse_sig'](e['signature'])
   if e['spec']['shape'] in ('mulmu','wtu','sumred'):txt=special(n,e,v)
   else:txt=g['gen_contract'](n,e['spec'],ret,ps,v)[0]
   text+='\n'+txt
  (out/f'rvv_contracts_vlen{v}.h').write_bytes(old+text.encode())
  # Optional named alternative keeps every original declaration byte-identical.
  (out/f'rvv_avl0_contracts_vlen{v}.h').write_text(f'''/* Include AFTER rvv_contracts_vlen{v}.h; call with where(avl0) vf = vf. */
/*@ Extern Coq (vsl0_ok : Z -> (Z -> Z) -> Prop) */
size_t __riscv_vsetvl_e8m2(size_t avl)
/*@ avl0 With (vf : Z -> Z)
    Require 0 <= avl && vsl0_ok({v//4}, vf) && emp
    Ensure __return == vsl_app(vf, avl@pre) && vsl0_ok({v//4}, vf) &&
      0 <= __return && __return <= avl@pre && __return <= {v//4} && emp */;
''')
 if out.resolve()!=HERE:
  (out/'rvv_ops_v174.json').write_bytes((HERE/'rvv_ops_v174.json').read_bytes())
if __name__=='__main__':generate(sys.argv[1])
