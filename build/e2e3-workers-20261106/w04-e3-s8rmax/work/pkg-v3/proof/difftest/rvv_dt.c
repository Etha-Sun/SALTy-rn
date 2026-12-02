/* Differential test of the RVV intrinsics used by the s8-rmax RVV kernel (fixed variant) against the named Coq functions of the
 * shared intrinsic contract library (vmax_tu_list, rmax_fold, sublist, Znth, vsetvl_rel). Runs on RISC-V 64 with V
 * (qemu-riscv64-static -cpu rv64,v=true,vlen=<VLEN>). argv[1] = VLEN in bits. Output: one record per line. */
#include <riscv_vector.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static uint64_t state = 0xD1B54A32D192ED03ull;
static uint64_t rnd(void) { state ^= state << 13; state ^= state >> 7; state ^= state << 17; return state; }
static int8_t r8(void) {
  static const int8_t edge[] = {-128, -127, -2, -1, 0, 1, 2, 126, 127};
  uint64_t r = rnd();
  return (r & 3) == 0 ? edge[(r >> 8) % 9] : (int8_t)(r >> 16);
}
static void pv(const int8_t *p, int n) { for (int i = 0; i < n; i++) printf(" %d", p[i]); }

int main(int argc, char **argv) {
  const long N = argc > 1 ? atol(argv[1]) : 128; /* m8 lanes = VLEN bits / 8 * 8 */
  const long N8 = N / 8;
  if ((long)__riscv_vsetvlmax_e8m8() != N) { fprintf(stderr, "unexpected VLMAX %ld\n", (long)__riscv_vsetvlmax_e8m8()); return 2; }
  static int8_t M[1024], Y[1024], O[1024], B[1024];

  /* vsetvl_e8m8: cases at the section boundaries plus random avl */
  {
    unsigned long long avls[4096]; int na = 0;
    for (long a = 1; a <= 8; a++) avls[na++] = a;
    for (long a = N - 4; a <= N + 4; a++) avls[na++] = a;
    for (long a = 2 * N - 4; a <= 2 * N + 4; a++) avls[na++] = a;
    for (int i = 0; i < 150; i++) avls[na++] = 1 + rnd() % (2 * N + 8);
    avls[na++] = 3 * N; avls[na++] = 5 * N + 1; avls[na++] = 1000; avls[na++] = 4096; avls[na++] = 1ull << 20;
    avls[na++] = 1ull << 40; avls[na++] = 1ull << 62; avls[na++] = 0x7fffffffffffffffull;
    for (int i = 0; i < na; i++)
      printf("VSETVL %llu %llu\n", avls[i], (unsigned long long)__riscv_vsetvl_e8m8(avls[i]));
  }
  /* vmax_vv_i8m8_tu (vd == vs2), tail undisturbed */
  for (int n = 0; n < 200; n++) {
    for (long i = 0; i < N; i++) { M[i] = r8(); Y[i] = r8(); }
    size_t vl = n == 0 ? 0 : n == 1 ? N : n == 2 ? 1 : n == 3 ? N - 1 : rnd() % (N + 1);
    vint8m8_t m = __riscv_vle8_v_i8m8(M, N), y = __riscv_vle8_v_i8m8(Y, N);
    m = __riscv_vmax_vv_i8m8_tu(m, m, y, vl);
    __riscv_vse8_v_i8m8(O, m, N);
    printf("VMAXTU %zu", vl); pv(M, N); pv(Y, N); pv(O, N); printf("\n");
  }
  /* vle8_v_i8m8: lanes [0,vl) defined */
  for (int n = 0; n < 200; n++) {
    for (long i = 0; i < N; i++) { M[i] = r8(); O[i] = 0; }
    size_t vl = n == 0 ? 0 : n == 1 ? N : n == 2 ? 1 : rnd() % (N + 1);
    vint8m8_t v = __riscv_vle8_v_i8m8(M, vl);
    __riscv_vse8_v_i8m8(O, v, vl);
    printf("VLE8 %zu", vl); pv(M, N); pv(O, N); printf("\n");
  }
  /* vle8_v_i8m1 with vl == 1: lane 0 defined; vmv.x.s reads lane 0 of an m1 register */
  for (int n = 0; n < 200; n++) {
    for (long i = 0; i < N8; i++) B[i] = r8();
    vint8m1_t b1 = __riscv_vle8_v_i8m1(B, 1);
    vint8m1_t bf = __riscv_vle8_v_i8m1(B, N8);
    printf("VLE8M1 %d %d\n", B[0], (int)__riscv_vmv_x_s_i8m1_i8(b1));
    printf("VMVXS"); pv(B, N8); printf(" %d\n", (int)__riscv_vmv_x_s_i8m1_i8(bf));
  }
  /* vredmax_vs_i8m8_i8m1: lane 0 = max(vs1[0], vs2[0..vl)) */
  for (int n = 0; n < 300; n++) {
    for (long i = 0; i < N; i++) M[i] = r8();
    for (long i = 0; i < N8; i++) B[i] = r8();
    size_t vl = n == 0 ? N : n == 1 ? 1 : 1 + rnd() % N;
    vint8m8_t v = __riscv_vle8_v_i8m8(M, N);
    vint8m1_t b = __riscv_vle8_v_i8m1(B, N8);
    vint8m1_t r = __riscv_vredmax_vs_i8m8_i8m1(v, b, vl);
    printf("REDMAX %zu", vl); pv(M, N); pv(B, N8); printf(" %d\n", (int)__riscv_vmv_x_s_i8m1_i8(r));
  }
  return 0;
}
