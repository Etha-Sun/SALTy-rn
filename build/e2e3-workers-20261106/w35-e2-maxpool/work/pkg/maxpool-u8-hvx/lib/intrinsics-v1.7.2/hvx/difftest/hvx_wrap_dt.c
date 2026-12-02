/* Differential-test hardware side for the contracts of the XNNPACK HVX SIMD wrappers (v1.7.1).  Runs under qemu-hexagon.
 * The functions under test are the ORIGINAL functions of the pinned XNNPACK headers src/xnnpack/simd/s8-hvx.h and u8-hvx.h
 * (xnn_max_*, xnn_min_*, xnn_set1_*, xnn_loadu_*, xnn_storeu_*, xnn_load_tail_*, xnn_load_tail_safe_*, xnn_store_tail_*), included
 * and called, never re-implemented (the call sites only add noinline so that the compiler cannot merge accesses).
 * Case file (argv[1]), one case per line:  OP <decimal scalars...> <hex vectors...>;  one result line per case: OP <fields...>.
 * Memory regions with a guard page: the tail-safe load places its n source bytes so that they end `gap` bytes before a PROT_NONE page,
 * so a read of even one byte beyond the n bytes faults (the harness dies and the run fails). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "src/xnnpack/simd/s8-hvx.h"
#include "src/xnnpack/simd/u8-hvx.h"

#define SENT 0xA5
static uint8_t buf[512] __attribute__((aligned(128)));
static uint8_t va[128] __attribute__((aligned(128))), vb[128] __attribute__((aligned(128))), vc[128] __attribute__((aligned(128)));
static char line[1 << 16];

#define NI __attribute__((noinline)) static
NI HVX_Vector w_max_s8(HVX_Vector a, HVX_Vector b) { return xnn_max_s8(a, b); }
NI HVX_Vector w_min_s8(HVX_Vector a, HVX_Vector b) { return xnn_min_s8(a, b); }
NI HVX_Vector w_max_u8(HVX_Vector a, HVX_Vector b) { return xnn_max_u8(a, b); }
NI HVX_Vector w_min_u8(HVX_Vector a, HVX_Vector b) { return xnn_min_u8(a, b); }
NI HVX_Vector w_set1_s8(int8_t v) { return xnn_set1_s8(v); }
NI HVX_Vector w_set1_u8(uint8_t v) { return xnn_set1_u8(v); }
NI HVX_Vector w_loadu_s8(const int8_t *p) { return xnn_loadu_s8(p); }
NI HVX_Vector w_load_s8(const int8_t *p) { return xnn_load_s8(p); }
NI HVX_Vector w_load_u8(const uint8_t *p) { return xnn_load_u8(p); }
NI HVX_Vector w_loadu_u8(const uint8_t *p) { return xnn_loadu_u8(p); }
NI void w_storeu_s8(int8_t *p, HVX_Vector v) { xnn_storeu_s8(p, v); }
NI void w_storeu_u8(uint8_t *p, HVX_Vector v) { xnn_storeu_u8(p, v); }
NI HVX_Vector w_ltail_s8(const int8_t *p, size_t n) { return xnn_load_tail_s8(p, n); }
NI HVX_Vector w_ltail_u8(const uint8_t *p, size_t n) { return xnn_load_tail_u8(p, n); }
NI HVX_Vector w_lsafe_s8(const int8_t *p, size_t n) { return xnn_load_tail_safe_s8(p, n); }
NI HVX_Vector w_lsafe_u8(const uint8_t *p, size_t n) { return xnn_load_tail_safe_u8(p, n); }
NI void w_stail_s8(int8_t *p, HVX_Vector v, size_t n) { xnn_store_tail_s8(p, v, n); }
NI void w_stail_u8(uint8_t *p, HVX_Vector v, size_t n) { xnn_store_tail_u8(p, v, n); }

static int hexv(char c) { return c <= '9' ? c - '0' : (c | 32) - 'a' + 10; }
static char *next_tok(char **p) {
  while (**p == ' ') (*p)++;
  char *s = *p;
  while (**p && **p != ' ' && **p != '\n') (*p)++;
  if (**p) { **p = 0; (*p)++; }
  return s;
}
static void rdhex(char **p, uint8_t *dst, int n) {
  char *t = next_tok(p);
  for (int i = 0; i < n; i++) dst[i] = (uint8_t)(hexv(t[2 * i]) * 16 + hexv(t[2 * i + 1]));
}
static void outhex(const char *op, const uint8_t *d, int n) {
  printf("%s ", op);
  for (int i = 0; i < n; i++) printf("%02x", d[i]);
  printf("\n");
}

int main(int argc, char **argv) {
  FILE *in = fopen(argv[1], "r");
  if (!in) return 2;
  size_t pg = (size_t)sysconf(_SC_PAGESIZE);
  uint8_t *gb = mmap(0, 3 * pg, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (gb == MAP_FAILED || mprotect(gb + 2 * pg, pg, PROT_NONE)) return 4;
  while (fgets(line, sizeof line, in)) {
    char *p = line;
    char *op = next_tok(&p);
    if (!*op) continue;
    if (!strcmp(op, "WMAX_S8") || !strcmp(op, "WMIN_S8") || !strcmp(op, "WMAX_U8") || !strcmp(op, "WMIN_U8")) {
      rdhex(&p, va, 128); rdhex(&p, vb, 128);
      HVX_Vector a = *(HVX_Vector *)va, b = *(HVX_Vector *)vb, r;
      if (!strcmp(op, "WMAX_S8")) r = w_max_s8(a, b);
      else if (!strcmp(op, "WMIN_S8")) r = w_min_s8(a, b);
      else if (!strcmp(op, "WMAX_U8")) r = w_max_u8(a, b);
      else r = w_min_u8(a, b);
      *(HVX_Vector *)vc = r;
      outhex(op, vc, 128);
    } else if (!strcmp(op, "WSET1_S8") || !strcmp(op, "WSET1_U8")) {
      int x = atoi(next_tok(&p));
      *(HVX_Vector *)vc = op[6] == 'S' ? w_set1_s8((int8_t)x) : w_set1_u8((uint8_t)x);
      outhex(op, vc, 128);
    } else if (!strcmp(op, "WLOADU_S8") || !strcmp(op, "WLOADU_U8") || !strcmp(op, "WLTAIL_S8") || !strcmp(op, "WLTAIL_U8")) {
      /* WLOADU_x off buf384 ; WLTAIL_x off n buf384 : the 128-byte window starts at buf+128+off (the tail load reads all 128 bytes) */
      int off = atoi(next_tok(&p));
      int tail = op[2] == 'T';
      int n = tail ? atoi(next_tok(&p)) : 128;
      uint8_t *src = buf + 128;
      memset(buf, SENT, sizeof buf);
      rdhex(&p, src, 384);
      HVX_Vector r;
      if (!tail) r = op[7] == 'S' ? w_loadu_s8((const int8_t *)(src + off)) : w_loadu_u8((const uint8_t *)(src + off));
      else r = op[7] == 'S' ? w_ltail_s8((const int8_t *)(src + off), (size_t)n) : w_ltail_u8((const uint8_t *)(src + off), (size_t)n);
      *(HVX_Vector *)vc = r;
      outhex(op, vc, 128);
    } else if (!strcmp(op, "WLOADA_S8") || !strcmp(op, "WLOADA_U8")) {
      /* aligned load xnn_load_*: the address buf+128+off is 128-byte aligned (off multiple of 128) */
      int off = atoi(next_tok(&p));
      uint8_t *src = buf + 128;
      memset(buf, SENT, sizeof buf);
      rdhex(&p, src, 384);
      *(HVX_Vector *)vc = op[7] == 'S' ? w_load_s8((const int8_t *)(src + off)) : w_load_u8((const uint8_t *)(src + off));
      outhex(op, vc, 128);
    } else if (!strcmp(op, "WSTOREU_S8") || !strcmp(op, "WSTOREU_U8") || !strcmp(op, "WSTAIL_S8") || !strcmp(op, "WSTAIL_U8")) {
      /* WSTOREU_x off v ; WSTAIL_x off n v : the whole 384-byte sentinel buffer is printed */
      int off = atoi(next_tok(&p));
      int tail = op[1] == 'S' && op[2] == 'T' && op[3] == 'A';
      int n = tail ? atoi(next_tok(&p)) : 128;
      rdhex(&p, va, 128);
      uint8_t *dst = buf + 128;
      memset(buf, SENT, sizeof buf);
      HVX_Vector v = *(HVX_Vector *)va;
      int sgn = op[strlen(op) - 2] == 'S';
      if (!tail) { if (sgn) w_storeu_s8((int8_t *)(dst + off), v); else w_storeu_u8((uint8_t *)(dst + off), v); }
      else { if (sgn) w_stail_s8((int8_t *)(dst + off), v, (size_t)n); else w_stail_u8((uint8_t *)(dst + off), v, (size_t)n); }
      printf("%s ", op);
      for (int i = 0; i < 384; i++) printf("%02x", dst[i]);
      printf("\n");
    } else if (!strcmp(op, "WLSAFE_S8") || !strcmp(op, "WLSAFE_U8")) {
      /* WLSAFE_x idx n gap bytes : the array is the idx+n bytes `bytes`, placed so that it ends gap bytes before the guard page; the
         function is called on array + idx with n and may read only [array+idx, array+idx+n) */
      int idx = atoi(next_tok(&p));
      int n = atoi(next_tok(&p));
      int gap = atoi(next_tok(&p));
      int len = idx + n;
      uint8_t *arr = gb + 2 * pg - gap - len;
      rdhex(&p, arr, len);
      HVX_Vector r = op[7] == 'S' ? w_lsafe_s8((const int8_t *)(arr + idx), (size_t)n) : w_lsafe_u8((const uint8_t *)(arr + idx), (size_t)n);
      *(HVX_Vector *)vc = r;
      outhex(op, vc, 128);
    } else if (!strcmp(op, "ARCH")) {
      printf("ARCH hvx_arch=%d hvx_len=%d\n", (int)__HVX_ARCH__, (int)__HVX_LENGTH__);
    } else {
      fprintf(stderr, "unknown op %s\n", op);
      return 3;
    }
  }
  return 0;
}
