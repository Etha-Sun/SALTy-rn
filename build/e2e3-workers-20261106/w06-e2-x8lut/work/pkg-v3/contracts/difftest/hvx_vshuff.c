/* difftest: Q6_W_vshuff_VVR, Q6_V_lo_W, Q6_V_hi_W  vs  hvx_vshuff / hvx_lo_W / hvx_hi_W */
#include "hvx_common.h"
int main(void) {
  hdr("hvx_vshuff.c");
  printf("Definition cases : list (Z * list Z * list Z * list Z * list Z) := [\n");
  int first = 1;
  /* every Rt in 0..255 four times (structured iota inputs once, random inputs three times);
     plus, once, negative and large Rt values (only bits 0..6 matter) */
  for (int pass = 0; pass < 4; pass++)
    for (int r = -4; r < 256 + 4; r++) {
      int rt = r;
      if (r < 0 || r >= 256) {
        if (pass) continue;
        rt = (r < 0) ? r : (r - 256) * 977 + 0x30000 - 5;
      }
      vec_t u, v, lo, hi;
      if (pass == 0) { fam(&u, 0); fam(&v, 1); }
      else { fam(&u, 5 + pass); fam(&v, 5 + pass); }
      HVX_VectorPair w = Q6_W_vshuff_VVR(ldv(&u), ldv(&v), rt);
      stv(&lo, Q6_V_lo_W(w)); stv(&hi, Q6_V_hi_W(w));
      if (!first) printf(";\n"); first = 0;
      printf("("); pint(rt); printf(", "); pvec(&u); printf(", "); pvec(&v); printf(", "); pvec(&lo); printf(", "); pvec(&hi); printf(")");
    }
  printf("].\n");
  printf("Definition ok (c : Z * list Z * list Z * list Z * list Z) : bool := match c with (rt, vu, vv, lo, hi) =>\n"
         "  zl_eqb (hvx_lo_W (hvx_vshuff vu vv rt)) lo && zl_eqb (hvx_hi_W (hvx_vshuff vu vv rt)) hi end.\n");
  ftr();
  return 0;
}
