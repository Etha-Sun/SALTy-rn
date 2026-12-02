// Differential-test driver for the LIST-LEVEL AVX intrinsic contracts (AvxLists.v): whole-register functions,
// data movement, loads/stores, the mask table and masked loads.  Output line:
//   <op> <la> <lb> <lc> <lr> <la words> <lb words> <lc words> <lr words>     (all hex u32; counts decimal)
// Inputs come from pool.bin (A, B, M of L u32 each, see gen_pool.py); run on this host (gcc -mavx).
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
static uint32_t *A, *B, *M;
static size_t L;
static void line(const char* op, const uint32_t* a, int la, const uint32_t* b, int lb, const uint32_t* c, int lc,
                 const uint32_t* r, int lr) {
  printf("%s %d %d %d %d", op, la, lb, lc, lr);
  for (int i = 0; i < la; i++) printf(" %08x", a[i]);
  for (int i = 0; i < lb; i++) printf(" %08x", b[i]);
  for (int i = 0; i < lc; i++) printf(" %08x", c[i]);
  for (int i = 0; i < lr; i++) printf(" %08x", r[i]);
  printf("\n");
}
static __m256 ld(const uint32_t* p) { return _mm256_loadu_ps((const float*) p); }
static void st(uint32_t* o, __m256 v) { _mm256_storeu_ps((float*) o, v); }
static __m128 ld4(const uint32_t* p) { return _mm_loadu_ps((const float*) p); }
static void st4(uint32_t* o, __m128 v) { _mm_storeu_ps((float*) o, v); }

#define BIN8(NAME, EXPR)                                         \
  static void run_##NAME(void) {                                 \
    for (size_t i = 0; i + 8 <= L; i += 8) {                     \
      __m256 a = ld(A + i), b = ld(B + i);                       \
      uint32_t o[8];                                             \
      st(o, (EXPR));                                             \
      line(#NAME, A + i, 8, B + i, 8, 0, 0, o, 8);               \
    }                                                            \
  }
BIN8(add_list, _mm256_add_ps(a, b))
BIN8(sub_list, _mm256_sub_ps(a, b))
BIN8(mul_list, _mm256_mul_ps(a, b))
BIN8(div_list, _mm256_div_ps(a, b))
BIN8(or_list, _mm256_or_ps(a, b))
BIN8(andnot_list, _mm256_andnot_ps(a, b))
BIN8(cmp_lt_os_list, _mm256_cmp_ps(a, b, _CMP_LT_OS))
BIN8(insertf128_hi_list, _mm256_insertf128_ps(a, _mm256_castps256_ps128(b), 1))

static void run_blendv_list(void) {
  for (size_t i = 0; i + 8 <= L; i += 8) {
    uint32_t o[8];
    st(o, _mm256_blendv_ps(ld(A + i), ld(B + i), ld(M + i)));
    line("blendv_list", A + i, 8, B + i, 8, M + i, 8, o, 8);
  }
}
static void run_loadu256(void) {
  for (size_t i = 0; i + 8 <= L; i += 8) {
    uint32_t o[8];
    st(o, _mm256_loadu_ps((const float*) (A + i)));
    line("loadu256", A + i, 8, 0, 0, 0, 0, o, 8);
  }
}
static void run_set1(void) {
  for (size_t i = 0; i < L; i++) {
    uint32_t o[8];
    float f;
    memcpy(&f, A + i, 4);
    st(o, _mm256_set1_ps(f));
    line("set1", A + i, 1, 0, 0, 0, 0, o, 8);
  }
}
static void run_cast_extract(void) {
  for (size_t i = 0; i + 8 <= L; i += 8) {
    uint32_t o[8];
    st4(o, _mm256_castps256_ps128(ld(A + i)));
    line("cast256_128", A + i, 8, 0, 0, 0, 0, o, 4);
    st4(o, _mm256_extractf128_ps(ld(A + i), 1));
    line("extractf128_hi", A + i, 8, 0, 0, 0, 0, o, 4);
    // castps128_ps256: only the low 4 lanes are defined
    st(o, _mm256_castps128_ps256(ld4(A + i)));
    line("cast128_256_lo", A + i, 4, 0, 0, 0, 0, o, 4);
    st4(o, _mm_castsi128_ps(_mm_castps_si128(ld4(A + i))));
    line("cast_roundtrip", A + i, 4, 0, 0, 0, 0, o, 4);
    uint32_t o4[4];
    _mm_storeu_si128((__m128i*) o4, _mm_castps_si128(ld4(A + i)));
    line("castps_si128", A + i, 4, 0, 0, 0, 0, o4, 4);
    st4(o, _mm_castsi128_ps(_mm_loadu_si128((const __m128i*) (A + i))));
    line("castsi128_ps", A + i, 4, 0, 0, 0, 0, o, 4);
    _mm_storeu_si128((__m128i*) o4, _mm_slli_epi32(_mm_loadu_si128((const __m128i*) (A + i)), 23));
    line("slli128_23", A + i, 4, 0, 0, 0, 0, o4, 4);
    st4(o, _mm_movehl_ps(ld4(A + i), ld4(B + i)));
    line("movehl", A + i, 4, B + i, 4, 0, 0, o, 4);
  }
}
static void run_stores(void) {
  for (size_t i = 0; i + 8 <= L; i += 8) {
    uint32_t o[8];
    // each store writes into a sentinel-filled buffer; only the written lanes are reported, the rest must keep the sentinel
    for (int k = 0; k < 8; k++) o[k] = 0xdeadbeefu;
    _mm256_storeu_ps((float*) o, ld(A + i));
    line("storeu256", A + i, 8, 0, 0, 0, 0, o, 8);
    for (int k = 0; k < 8; k++) o[k] = 0xdeadbeefu;
    _mm_storeu_ps((float*) o, ld4(A + i));
    line("storeu128", A + i, 4, 0, 0, 0, 0, o, 8);
    for (int k = 0; k < 8; k++) o[k] = 0xdeadbeefu;
    _mm_storel_pi((__m64*) o, ld4(A + i));
    line("storel_pi", A + i, 4, 0, 0, 0, 0, o, 8);
    for (int k = 0; k < 8; k++) o[k] = 0xdeadbeefu;
    _mm_store_ss((float*) o, ld4(A + i));
    line("store_ss", A + i, 4, 0, 0, 0, 0, o, 8);
  }
}
// the mask table of the AVX tail, as in the kernel; loadu_si256 at element offsets 0..6 (and a random table)
static void run_loadu_si256(void) {
  int32_t T[14] = {-1, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0};
  uint32_t t[14], o[8];
  for (int k = 0; k < 14; k++) t[k] = (uint32_t) T[k];
  for (int i = 0; i <= 6; i++) {
    _mm256_storeu_si256((__m256i*) o, _mm256_loadu_si256((const __m256i*) (T + i)));
    uint32_t idx = (uint32_t) i;
    line("loadu_si256_table", t, 14, &idx, 1, 0, 0, o, 8);
  }
  for (size_t s = 0; s + 14 <= L; s += 14) {
    int32_t R[14];
    memcpy(R, A + s, 56);
    for (int i = 0; i <= 6; i++) {
      _mm256_storeu_si256((__m256i*) o, _mm256_loadu_si256((const __m256i*) (R + i)));
      uint32_t idx = (uint32_t) i;
      line("loadu_si256_rand", A + s, 14, &idx, 1, 0, 0, o, 8);
    }
  }
}
// _mm256_maskload_ps: (1) arbitrary masks on a fully readable buffer, (2) prefix masks k = 0..8 where only k floats are
// readable (the buffer ends at an inaccessible page: masked-out lanes must not fault)
static void run_maskload(void) {
  for (size_t i = 0; i + 8 <= L; i += 8) {
    uint32_t o[8];
    st(o, _mm256_maskload_ps((const float*) (A + i), _mm256_castps_si256(ld(M + i))));
    line("maskload_rand", M + i, 8, A + i, 8, 0, 0, o, 8);
  }
  long pg = sysconf(_SC_PAGESIZE);
  char* m = mmap(0, 2 * pg, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (m == MAP_FAILED) exit(3);
  if (mprotect(m + pg, pg, PROT_NONE)) exit(4);
  for (size_t s = 0; s + 8 <= L; s += 8) {
    for (int k = 0; k <= 8; k++) {
      uint32_t* buf = (uint32_t*) (m + pg - 4 * k);
      memcpy(buf, A + s, 4 * k);
      uint32_t mask[8], o[8];
      for (int j = 0; j < 8; j++) mask[j] = j < k ? 0xffffffffu : 0u;
      st(o, _mm256_maskload_ps((const float*) buf, _mm256_loadu_si256((const __m256i*) mask)));
      uint32_t kk = (uint32_t) k;
      line("maskload_prefix", mask, 8, A + s, k, &kk, 1, o, 8);
    }
  }
}
int main(int argc, char** argv) {
  FILE* f = fopen(argv[1], "rb");
  fseek(f, 0, SEEK_END);
  long bytes = ftell(f);
  fseek(f, 0, SEEK_SET);
  uint32_t* all = malloc(bytes);
  if (fread(all, 1, bytes, f) != (size_t) bytes) return 2;
  fclose(f);
  L = bytes / 12;
  A = all; B = all + L; M = all + 2 * L;
  run_add_list(); run_sub_list(); run_mul_list(); run_div_list(); run_or_list(); run_andnot_list();
  run_cmp_lt_os_list(); run_insertf128_hi_list(); run_blendv_list(); run_loadu256(); run_set1(); run_cast_extract();
  run_stores(); run_loadu_si256(); run_maskload();
  return 0;
}
