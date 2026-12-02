/* difftest of the composition, run with the real intrinsics in the target's operation order:
   argv[1]=0: hvx_lut_vtable ; argv[1]=1: hvx_lut_block   (HvxLutCore.v) */
#include "hvx_common.h"
static uint8_t tbl[256] __attribute__((aligned(128)));
int main(int argc, char **argv) {
  int which = (argc > 1) ? argv[1][0] - '0' : 0;
  hdr(which ? "hvx_block.c (block)" : "hvx_block.c (vtable)");
  int first = 1;
  if (!which) {
    printf("Definition cases : list (list Z * list Z) := [\n");
    for (int k = 0; k < 40; k++) {
      vec_t t, o; fam(&t, k % NFAM);
      HVX_Vector vt = ldv(&t);
      stv(&o, Q6_V_lo_W(Q6_W_vshuff_VVR(Q6_V_vror_VR(vt, 64), vt, -1)));
      if (!first) printf(";\n"); first = 0;
      printf("("); pvec(&t); printf(", "); pvec(&o); printf(")");
    }
    printf("].\n");
    printf("Definition ok (c : list Z * list Z) : bool := match c with (vt, out) => zl_eqb (hvx_lut_vtable vt) out end.\n");
  } else {
    printf("Definition cases : list (list Z * list Z * list Z) := [\n");
    for (int k = 0; k < 60; k++) {
      vec_t x, o;
      for (int i = 0; i < 256; i++) tbl[i] = (k % 5 == 0) ? (uint8_t)i : (k % 5 == 1) ? (uint8_t)(255 - i) : rbyte();
      fam(&x, (k < 3) ? k : (k % 3 == 0 ? 0 : k % 3 == 1 ? 1 : 5 + k % 4));
      const HVX_Vector vt_lo = *((const HVX_UVector *)tbl);
      const HVX_Vector vt_hi = *((const HVX_UVector *)(tbl + 128));
      const HVX_Vector vtable0 = Q6_V_lo_W(Q6_W_vshuff_VVR(Q6_V_vror_VR(vt_lo, 64), vt_lo, -1));
      const HVX_Vector vtable1 = Q6_V_lo_W(Q6_W_vshuff_VVR(Q6_V_vror_VR(vt_hi, 64), vt_hi, -1));
      const HVX_Vector vx = ldv(&x);
      HVX_Vector vy = Q6_Vb_vlut32_VbVbR(vx, vtable0, 0);
      vy = Q6_Vb_vlut32or_VbVbVbR(vy, vx, vtable0, 1);
      vy = Q6_Vb_vlut32or_VbVbVbR(vy, vx, vtable0, 2);
      vy = Q6_Vb_vlut32or_VbVbVbR(vy, vx, vtable0, 3);
      vy = Q6_Vb_vlut32or_VbVbVbR(vy, vx, vtable1, 4);
      vy = Q6_Vb_vlut32or_VbVbVbR(vy, vx, vtable1, 5);
      vy = Q6_Vb_vlut32or_VbVbVbR(vy, vx, vtable1, 6);
      vy = Q6_Vb_vlut32or_VbVbVbR(vy, vx, vtable1, 7);
      stv(&o, vy);
      if (!first) printf(";\n"); first = 0;
      printf("("); pbytes(tbl, 256); printf(", "); pvec(&x); printf(", "); pvec(&o); printf(")");
    }
    printf("].\n");
    printf("Definition ok (c : list Z * list Z * list Z) : bool := match c with (tb, vx, out) => zl_eqb (hvx_lut_block tb vx) out end.\n");
  }
  ftr();
  return 0;
}
