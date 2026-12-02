/* difftest: Q6_V_vror_VR  vs  hvx_vror (HvxModel.v) */
#include "hvx_common.h"
int main(void) {
  static const int rts[] = {0,1,2,3,7,8,15,16,31,32,63,64,65,100,127,128,129,200,255,256,257,300,1000,-1,-2,-64,-65,-127,-128,-129,-300,
                            0x7fffffff, (int)0x80000000, 0x12345680};
  const int nrt = sizeof rts / sizeof rts[0];
  hdr("hvx_vror.c");
  printf("Definition cases : list (Z * list Z * list Z) := [\n");
  int first = 1;
  for (int r = 0; r < nrt; r++)
    for (int k = 0; k < NFAM; k++) {
      vec_t u, o; fam(&u, k);
      stv(&o, Q6_V_vror_VR(ldv(&u), rts[r]));
      if (!first) printf(";\n"); first = 0;
      printf("("); pint(rts[r]); printf(", "); pvec(&u); printf(", "); pvec(&o); printf(")");
    }
  printf("].\n");
  printf("Definition ok (c : Z * list Z * list Z) : bool := match c with (rt, vu, out) => zl_eqb (hvx_vror vu rt) out end.\n");
  ftr();
  return 0;
}
