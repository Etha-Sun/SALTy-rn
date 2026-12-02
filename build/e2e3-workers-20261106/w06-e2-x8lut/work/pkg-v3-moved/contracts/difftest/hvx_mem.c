/* difftest: unaligned HVX_UVector load (argv[1]=0) / store (argv[1]=1)  vs  hvx_vloadu / hvx_vstore */
#include "hvx_common.h"
static uint8_t mem[512] __attribute__((aligned(128)));
static uint8_t mem2[512] __attribute__((aligned(128)));
int main(int argc, char **argv) {
  int which = (argc > 1) ? argv[1][0] - '0' : 0;
  hdr(which ? "hvx_mem.c (vstore)" : "hvx_mem.c (vloadu)");
  for (int i = 0; i < 512; i++) mem[i] = rbyte();
  printf("Definition mem0 : list Z := "); pbytes(mem, 512); printf(".\n");
  int first = 1;
  if (!which) {
    printf("Definition cases : list (Z * list Z) := [\n");
    for (int a = 0; a <= 384; a++) {
      vec_t o; stv(&o, *(const HVX_UVector *)(mem + a));
      if (!first) printf(";\n"); first = 0;
      printf("(%d, ", a); pvec(&o); printf(")");
    }
    printf("].\n");
    printf("Definition ok (c : Z * list Z) : bool := match c with (a, out) => zl_eqb (hvx_vloadu mem0 a) out end.\n");
  } else {
    printf("Definition cases : list (Z * list Z * list Z) := [\n");
    for (int a = 0; a <= 384; a++) {
      vec_t v; fam(&v, 5 + (a & 3));
      memcpy(mem2, mem, 512);
      *(HVX_UVector *)(mem2 + a) = ldv(&v);
      if (!first) printf(";\n"); first = 0;
      printf("(%d, ", a); pvec(&v); printf(", "); pbytes(mem2, 512); printf(")");
    }
    printf("].\n");
    printf("Definition ok (c : Z * list Z * list Z) : bool := match c with (a, v, out) => zl_eqb (hvx_vstore mem0 a v) out end.\n");
  }
  ftr();
  return 0;
}
