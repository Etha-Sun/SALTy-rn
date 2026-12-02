/* difftest: Q6_Vb_vlut32_VbVbR (argv[1]=0) and Q6_Vb_vlut32or_VbVbVbR (argv[1]=1)
   vs hvx_vlut32 / hvx_vlut32or.
   Rt is a run-time value here (R-form register operand): 0..7, values >7 (only Rt&7 and bit 1 must matter), negatives. */
#include "hvx_common.h"
static const int rts[] = {0,1,2,3,4,5,6,7, 8,9,10,11,12,13,14,15, 16,17,31,32,100,127,128,254,255,256,259,-1,-2,-8,-5, (int)0x80000003, 0x7ffffff6};
int main(int argc, char **argv) {
  int which = (argc > 1) ? argv[1][0] - '0' : 0;
  const int nrt = sizeof rts / sizeof rts[0];
  hdr(which ? "hvx_vlut32.c (vlut32or)" : "hvx_vlut32.c (vlut32)");
  if (!which) printf("Definition cases : list (Z * list Z * list Z * list Z) := [\n");
  else printf("Definition cases : list (Z * list Z * list Z * list Z * list Z) := [\n");
  int first = 1;
  for (int r = 0; r < nrt; r++)
    for (int k = 0; k < NFAM; k++)
      for (int t = 0; t < 2; t++) {
        vec_t x, tb, acc, o; fam(&x, k); fam(&tb, t ? 7 : 8); fam(&acc, 9);
        if (!which) stv(&o, Q6_Vb_vlut32_VbVbR(ldv(&x), ldv(&tb), rts[r]));
        else        stv(&o, Q6_Vb_vlut32or_VbVbVbR(ldv(&acc), ldv(&x), ldv(&tb), rts[r]));
        if (!first) printf(";\n"); first = 0;
        printf("("); pint(rts[r]); printf(", ");
        if (which) { pvec(&acc); printf(", "); }
        pvec(&x); printf(", "); pvec(&tb); printf(", "); pvec(&o); printf(")");
      }
  printf("].\n");
  if (!which)
    printf("Definition ok (c : Z * list Z * list Z * list Z) : bool := match c with (rt, vx, tb, out) => zl_eqb (hvx_vlut32 vx tb rt) out end.\n");
  else
    printf("Definition ok (c : Z * list Z * list Z * list Z * list Z) : bool := match c with (rt, acc, vx, tb, out) => zl_eqb (hvx_vlut32or acc vx tb rt) out end.\n");
  ftr();
  return 0;
}
