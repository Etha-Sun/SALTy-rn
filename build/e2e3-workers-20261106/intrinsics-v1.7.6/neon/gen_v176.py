#!/usr/bin/env python3
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
ADDITION='''
/* v1.7.6 addition. Mixed readable window; original qcpo_vld1_u8 is unchanged.
   Same R47-style abstraction as the established f32/u32 mixed-window loads. */
/*@ Import Coq Require Import NeonLib.NeonMixedU8 */
/*@ Extern Coq (u8_some_all : list Z -> list (option Z))
               (u8_some_pre : list Z -> Z -> list (option Z))
               (UCharArray::mixed_full : Z -> Z -> list (option Z) -> Assertion)
               (n_vld1_u8_mix_rel : Z -> list (option Z) -> list Z -> Prop) */
void qcpo_vld1_u8_mixed(uint8x8_t *qcp_r, const uint8_t *p)
/*@ With (base : Z) (n : Z) (idx : Z) (S : list (option Z))
    Require 0 <= idx && idx+8 <= n && p == pointer_offset(base, idx, unsigned char) &&
      UCharArray::mixed_full(base, n, S) * UCharArray::undef_full(qcp_r->s, 8)
    Ensure exists (R : list Z), n_vld1_u8_mix_rel(idx, S, R) &&
      UCharArray::mixed_full(base, n, S) * UCharArray::full(qcp_r@pre->s, 8, R) */;
'''
def generate(out):
 out=Path(out);out.mkdir(parents=True,exist_ok=True)
 (out/'neon_contracts.h').write_bytes((HERE.parent/'baseline-v175/neon/neon_contracts.h').read_bytes()+ADDITION.encode())
if __name__=='__main__':generate(sys.argv[1])
