/* Differential test of the RVV intrinsics of the shared contract library (lib/contracts/rvv/decls.h.in) against the named Coq
 * functions (vsetvl_rel, vmax_tu_list, vmin_tu_list, rmax_fold, rmin_fold, sublist, Znth), for BOTH i8 (s8) and u8:
 *   vsetvl_e8m8, vle8 m8 (defined lanes [0,vl)), vle8 m1 (vl = 1), vmax/vmin_vv_*m8_tu (vd == vs2, all N lanes),
 *   vredmax/vredmin_vs_*m8_*m1, vmv_x_s_*m1.
 * Runs on RISC-V 64 with V 1.0 (qemu-riscv64-static -cpu rv64,v=true,vlen=<VLEN>,vext_spec=v1.0).  argv[1] = VLEN in bits
 * (m8 lanes N = VLEN, m1 lanes N8 = VLEN/8).  Output: one record per line, "<KIND>_<i8|u8> <ints...>" (VSETVL has no suffix). */
#include <riscv_vector.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static uint64_t state = 0xD1B54A32D192ED03ull;
static uint64_t rnd(void) { state ^= state << 13; state ^= state >> 7; state ^= state << 17; return state; }
static const uint8_t EDGE[9] = {0, 1, 2, 126, 127, 128, 129, 254, 255};
static uint8_t rb(void) {
  uint64_t r = rnd();
  return (r & 3) == 0 ? EDGE[(r >> 8) % 9] : (uint8_t)(r >> 16);
}
static void pv(const void *p, long n, int sgn) {
  const uint8_t *q = (const uint8_t *)p;
  for (long i = 0; i < n; i++) {
    if (sgn) printf(" %d", (int)(int8_t)q[i]);
    else printf(" %u", (unsigned)q[i]);
  }
}

/* S: i8|u8, T: element type, VM8/VM1: vector types, MX/MN: vmax|vmaxu, vmin|vminu, RX/RN: vredmax|vredmaxu, vredmin|vredminu */
#define SUITE(S, T, VM8, VM1, MX, MN, RX, RN, SGN)                                                                       \
  static void suite_##S(long N, long N8) {                                                                               \
    static T M[1024], Y[1024], O[1024], O2[1024], B[1024];                                                               \
    /* vmax/vmin _tu (vd == vs2), tail undisturbed, all N lanes */                                                       \
    for (int n = 0; n < 200; n++) {                                                                                      \
      for (long i = 0; i < N; i++) { M[i] = (T)rb(); Y[i] = (rnd() & 7) == 0 ? M[i] : (T)rb(); }                         \
      size_t vl = n == 0 ? 0 : n == 1 ? N : n == 2 ? 1 : n == 3 ? N - 1 : rnd() % (N + 1);                               \
      VM8 m = __riscv_vle8_v_##S##m8(M, N), y = __riscv_vle8_v_##S##m8(Y, N);                                            \
      VM8 mx = __riscv_##MX##_vv_##S##m8_tu(m, m, y, vl);                                                                \
      VM8 mn = __riscv_##MN##_vv_##S##m8_tu(m, m, y, vl);                                                                \
      __riscv_vse8_v_##S##m8(O, mx, N);                                                                                  \
      __riscv_vse8_v_##S##m8(O2, mn, N);                                                                                 \
      printf("VMAXTU_" #S " %zu", vl); pv(M, N, SGN); pv(Y, N, SGN); pv(O, N, SGN); printf("\n");                        \
      printf("VMINTU_" #S " %zu", vl); pv(M, N, SGN); pv(Y, N, SGN); pv(O2, N, SGN); printf("\n");                       \
    }                                                                                                                    \
    /* vle8 m8: lanes [0,vl) defined */                                                                                  \
    for (int n = 0; n < 200; n++) {                                                                                      \
      for (long i = 0; i < N; i++) { M[i] = (T)rb(); O[i] = 0; }                                                         \
      size_t vl = n == 0 ? 0 : n == 1 ? N : n == 2 ? 1 : rnd() % (N + 1);                                                \
      VM8 v = __riscv_vle8_v_##S##m8(M, vl);                                                                             \
      __riscv_vse8_v_##S##m8(O, v, vl);                                                                                  \
      printf("VLE8_" #S " %zu", vl); pv(M, N, SGN); pv(O, N, SGN); printf("\n");                                         \
    }                                                                                                                    \
    /* vle8 m1 with vl == 1: lane 0 defined; vmv.x.s reads lane 0 of an m1 register */                                   \
    for (int n = 0; n < 200; n++) {                                                                                      \
      for (long i = 0; i < N8; i++) B[i] = n < 9 ? (T)EDGE[(n + i) % 9] : (T)rb();                                       \
      VM1 b1 = __riscv_vle8_v_##S##m1(B, 1);                                                                             \
      VM1 bf = __riscv_vle8_v_##S##m1(B, N8);                                                                            \
      T r1 = (T)__riscv_vmv_x_s_##S##m1_##S(b1), rf = (T)__riscv_vmv_x_s_##S##m1_##S(bf);                                \
      printf("VLE8M1_" #S); pv(B, 1, SGN); pv(&r1, 1, SGN); printf("\n");                                                \
      printf("VMVXS_" #S); pv(B, N8, SGN); pv(&rf, 1, SGN); printf("\n");                                                \
    }                                                                                                                    \
    /* vredmax/vredmin: lane 0 = max/min(vs1[0], vs2[0..vl)) */                                                          \
    for (int n = 0; n < 300; n++) {                                                                                      \
      for (long i = 0; i < N; i++) M[i] = (T)rb();                                                                       \
      for (long i = 0; i < N8; i++) B[i] = (T)rb();                                                                      \
      size_t vl = n == 0 ? N : n == 1 ? 1 : n == 2 ? N - 1 : 1 + rnd() % N;                                              \
      VM8 v = __riscv_vle8_v_##S##m8(M, N);                                                                              \
      VM1 b = __riscv_vle8_v_##S##m1(B, N8);                                                                             \
      T rx = (T)__riscv_vmv_x_s_##S##m1_##S(__riscv_##RX##_vs_##S##m8_##S##m1(v, b, vl));                                \
      T rn = (T)__riscv_vmv_x_s_##S##m1_##S(__riscv_##RN##_vs_##S##m8_##S##m1(v, b, vl));                                \
      printf("REDMAX_" #S " %zu", vl); pv(M, N, SGN); pv(B, N8, SGN); pv(&rx, 1, SGN); printf("\n");                     \
      printf("REDMIN_" #S " %zu", vl); pv(M, N, SGN); pv(B, N8, SGN); pv(&rn, 1, SGN); printf("\n");                     \
    }                                                                                                                    \
  }

SUITE(i8, int8_t, vint8m8_t, vint8m1_t, vmax, vmin, vredmax, vredmin, 1)
SUITE(u8, uint8_t, vuint8m8_t, vuint8m1_t, vmaxu, vminu, vredmaxu, vredminu, 0)

int main(int argc, char **argv) {
  const long N = argc > 1 ? atol(argv[1]) : 128;
  const long N8 = N / 8;
  if ((long)__riscv_vsetvlmax_e8m8() != N) { fprintf(stderr, "unexpected VLMAX %ld\n", (long)__riscv_vsetvlmax_e8m8()); return 2; }

  /* vsetvl_e8m8: cases at the section boundaries (avl <= VLMAX, VLMAX < avl < 2 VLMAX, avl >= 2 VLMAX) plus random avl */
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
  suite_i8(N, N8);
  suite_u8(N, N8);
  return 0;
}
