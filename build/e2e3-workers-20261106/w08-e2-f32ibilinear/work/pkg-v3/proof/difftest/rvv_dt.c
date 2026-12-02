/* Differential test of the RVV intrinsics used by xnn_f32_ibilinear_ukernel__rvv_u4v (e32, LMUL=4) against the named Coq
 * functions of proof/bridge/IbSpec/IbSpec.v (vsetvl_rel, vle_lanes, vsub_lanes, vadd_lanes, vmulf_lanes, vse_vals + ib_write).
 * Runs on RISC-V 64 with V (qemu-riscv64-static -cpu rv64,v=true,vlen=<VLEN>).
 *   argv[1] = VLEN in bits (checked against vsetvlmax), argv[2] = frm (default 0 = RNE; 1 = RTZ is a negative control)
 * Output: one record per line, all values unsigned decimal (float lanes as their 32-bit patterns).
 *   FRM <frm read back>         VLMAX <N>
 *   VSETVL avl vl
 *   VLE   vl k   | src[N+8] | out[vl]          out = vse(vle(src+k, vl), vl)
 *   VSUB  vl     | A[N] | B[N] | out[vl]       out = vse(vfsub.vv(A, B, vl), vl)       (A, B loaded with vl = VLMAX)
 *   VADD  vl     | A[N] | B[N] | out[vl]
 *   VMULF vl s   | A[N] | out[vl]              out = vse(vfmul.vf(A, s, vl), vl)
 *   VSE   vl s   | A[N] | Lin[N+16] | Lout[N+16]   Lout = Lin with vse32(Lout+s, A, vl)
 *   GUARD <n>                                  number of guard-cell violations observed by the harness itself
 * For VSUB/VADD/VMULF/VLE the destination buffer is pre-filled with a non-NaN sentinel and cells >= vl are checked. */
#include <riscv_vector.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t state = 0x9E3779B97F4A7C15ull;
static uint64_t rnd(void) { state ^= state << 13; state ^= state >> 7; state ^= state << 17; return state * 0x2545F4914F6CDD1Dull; }
static uint32_t r32(void) { return (uint32_t)(rnd() >> 24); }

static const uint32_t POOL[] = {
  0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x00000001, 0x80000001, 0x007fffff, 0x807fffff, 0x00800000, 0x80800000,
  0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000, 0x7fc00000, 0xffc00000, 0x7f800001, 0xff800001, 0x7fa00000, 0x7fffffff,
  0x7fc00001, 0x3f800001, 0x33800000, 0x34000000, 0x33c00000, 0x4b000000, 0x4b000001, 0x4b7fffff, 0x40000000, 0x3f000000,
  0x40490fdb, 0x40400000, 0x7e800000, 0x00400000, 0x3f7fffff, 0x7f000000, 0x1f800000, 0xc0a00000};
#define NPOOL ((int)(sizeof(POOL) / sizeof(POOL[0])))
#define SENT 0x12345678u /* non-NaN sentinel */

static uint32_t lane(int mode) {
  uint32_t r = r32();
  switch (mode) {
    case 0: return POOL[r % NPOOL];
    case 1: return r32();
    case 2: return (r & 0x807fffffu) | ((0x70u + (r32() % 0x20u)) << 23);            /* exponents around 1.0 */
    case 3: return (r & 0x807fffffu) | ((r32() % 4u) << 23);                         /* denormal / tiny */
    case 4: return (r & 0x807fffffu) | ((0xe8u + (r32() % 0x17u)) << 23);            /* huge, incl. overflow and Inf/NaN */
    case 5: return (r & 0x807fffffu) | ((0x3cu + (r32() % 0x08u)) << 23);            /* products underflow into denormals */
    default: { int m = (int)(r32() % 7u); return m == 6 ? POOL[r32() % NPOOL] : lane(m == 0 ? 1 : m); }
  }
}
static void fill(uint32_t *v, int n, int mode) { for (int i = 0; i < n; i++) v[i] = lane(mode); }
/* B lane related to A lane: close (cancellation), opposite sign close, or independent */
static void fillb(uint32_t *b, const uint32_t *a, int n, int mode) {
  for (int i = 0; i < n; i++) {
    uint32_t r = r32() % 8u;
    if (r == 0) b[i] = a[i] ^ (r32() & 7u);
    else if (r == 1) b[i] = (a[i] ^ 0x80000000u) ^ (r32() & 3u);
    else if (r == 2) b[i] = a[i];
    else if (r == 3) b[i] = a[i] ^ 0x80000000u;
    else b[i] = lane(mode);
  }
}

static long N;
static long guard_viol = 0;
#define MAXN 64
static uint32_t A[MAXN], B[MAXN], SRC[MAXN + 8], OUT[MAXN + 8], L[MAXN + 16], L2[MAXN + 16];

static void pv(const uint32_t *p, long n) { for (long i = 0; i < n; i++) printf(" %u", p[i]); }
static void sep(void) { printf(" |"); }

static void guard_check(long vl) {
  for (long i = vl; i < MAXN + 8; i++) if (OUT[i] != SENT) { guard_viol++; return; }
}
static void clear_out(void) { for (int i = 0; i < MAXN + 8; i++) OUT[i] = SENT; }

static void do_vle(size_t vl, int k) {
  clear_out();
  vfloat32m4_t v = __riscv_vle32_v_f32m4((const float *)(SRC + k), vl);
  __riscv_vse32_v_f32m4((float *)OUT, v, vl);
  guard_check(vl);
  printf("VLE %zu %d |", vl, k); pv(SRC, N + 8); sep(); pv(OUT, (long)vl); printf("\n");
}
static void do_bin(int op, size_t vl) {
  clear_out();
  vfloat32m4_t a = __riscv_vle32_v_f32m4((const float *)A, N), b = __riscv_vle32_v_f32m4((const float *)B, N);
  vfloat32m4_t r = op == 0 ? __riscv_vfsub_vv_f32m4(a, b, vl) : __riscv_vfadd_vv_f32m4(a, b, vl);
  __riscv_vse32_v_f32m4((float *)OUT, r, vl);
  guard_check(vl);
  printf("%s %zu |", op == 0 ? "VSUB" : "VADD", vl); pv(A, N); sep(); pv(B, N); sep(); pv(OUT, (long)vl); printf("\n");
}
static void do_mulf(size_t vl, uint32_t sbits) {
  clear_out();
  float s; memcpy(&s, &sbits, 4);
  vfloat32m4_t a = __riscv_vle32_v_f32m4((const float *)A, N);
  vfloat32m4_t r = __riscv_vfmul_vf_f32m4(a, s, vl);
  __riscv_vse32_v_f32m4((float *)OUT, r, vl);
  guard_check(vl);
  printf("VMULF %zu %u |", vl, sbits); pv(A, N); sep(); pv(OUT, (long)vl); printf("\n");
}
static void do_vse(size_t vl, int s) {
  for (int i = 0; i < N + 16; i++) L[i] = (i % 5 == 0) ? 0x7f7fffffu - (uint32_t)i : SENT + (uint32_t)i; /* non-NaN, distinct */
  memcpy(L2, L, sizeof(L));
  vfloat32m4_t a = __riscv_vle32_v_f32m4((const float *)A, N);
  __riscv_vse32_v_f32m4((float *)(L2 + s), a, vl);
  printf("VSE %zu %d |", vl, s); pv(A, N); sep(); pv(L, N + 16); sep(); pv(L2, N + 16); printf("\n");
}

/* one random case of every kind for a given vl */
static void all_kinds(size_t vl, int mode) {
  fill(A, N, mode); fillb(B, A, N, mode);
  for (int i = 0; i < N + 8; i++) SRC[i] = lane(mode);
  do_vle(vl, (int)(r32() % 8u));
  do_bin(0, vl);
  do_bin(1, vl);
  do_mulf(vl, (r32() & 1) ? POOL[r32() % NPOOL] : lane(mode));
  do_vse(vl, (int)(r32() % 16u));
}

int main(int argc, char **argv) {
  const long VLEN = argc > 1 ? atol(argv[1]) : 128;
  const long frm = argc > 2 ? atol(argv[2]) : 0;
  N = 4 * VLEN / 32;
  if ((long)__riscv_vsetvlmax_e32m4() != N || N > MAXN) { fprintf(stderr, "unexpected VLMAX %ld (N=%ld)\n", (long)__riscv_vsetvlmax_e32m4(), N); return 2; }
  __asm__ volatile("csrw frm, %0" ::"r"(frm));
  long frm_rb; __asm__ volatile("csrr %0, frm" : "=r"(frm_rb));
  printf("FRM %ld\nVLMAX %ld\n", frm_rb, N);
  state ^= (uint64_t)VLEN * 0x1000193ull;

  /* ---- vsetvl_e32m4 sweep: 0..3N+8, boundaries, huge (<= 2^63-1, the contract's range) */
  size_t avls[1024]; int na = 0;
  for (long a = 0; a <= 3 * N + 8; a++) avls[na++] = (size_t)a;
  for (int i = 0; i < 100; i++) avls[na++] = 1 + rnd() % (8 * N);
  { size_t big[] = {1000, 4096, 65536, 1ull << 20, (1ull << 31) - 1, 1ull << 31, 1ull << 32, (1ull << 32) + 5, 1ull << 40, 1ull << 62,
                    0x7ffffffffffffffeull, 0x7fffffffffffffffull};
    for (unsigned i = 0; i < sizeof(big) / sizeof(big[0]); i++) avls[na++] = big[i]; }
  size_t vls[1024];
  for (int i = 0; i < na; i++) { vls[i] = __riscv_vsetvl_e32m4(avls[i]); printf("VSETVL %zu %zu\n", avls[i], vls[i]); }

  /* ---- A. every vl in 0..N, several random cases per vl (all modes) */
  for (long vl = 0; vl <= N; vl++)
    for (int rep = 0; rep < 12; rep++) all_kinds((size_t)vl, rep % 7);
  /* ---- B. vl returned by vsetvl for the avl sweep (all distinct avls) */
  for (int i = 0; i < na; i++) all_kinds(vls[i], i % 7);
  /* ---- C. edge-pool cross product, packed into full-width vectors (every lane compared) */
  {
    int total = NPOOL * NPOOL, idx = 0;
    while (idx < total) {
      for (int j = 0; j < N; j++) { int t = (idx + j) % total; A[j] = POOL[t / NPOOL]; B[j] = POOL[t % NPOOL]; }
      do_bin(0, (size_t)N); do_bin(1, (size_t)N);
      idx += (int)N;
    }
    /* every pool scalar against every pool lane value, and against random lanes */
    for (int si = 0; si < NPOOL; si++) {
      for (int j = 0; j < N; j++) A[j] = POOL[(j + si) % NPOOL];
      do_mulf((size_t)N, POOL[si]);
      fill(A, N, 6); do_mulf((size_t)N, POOL[si]);
    }
    for (int i = 0; i < NPOOL; i++) {
      for (int j = 0; j < N; j++) A[j] = POOL[(j + i) % NPOOL];
      for (int j = 0; j < N + 8; j++) SRC[j] = POOL[(j + i) % NPOOL];
      do_vse((size_t)N, i % 16); do_vle((size_t)N, i % 8);
    }
  }
  /* ---- D. extra random full-width vectors */
  for (int rep = 0; rep < 150; rep++) all_kinds((size_t)N, rep % 7);
  printf("GUARD %ld\n", guard_viol);
  return 0;
}
