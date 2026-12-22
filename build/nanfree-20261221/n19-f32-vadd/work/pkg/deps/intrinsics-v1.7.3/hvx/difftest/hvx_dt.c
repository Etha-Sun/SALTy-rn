/* Differential-test hardware side for the unified HVX library (lib/hvx).  Runs under qemu-hexagon.
 * Reads a case file (argv[1]); one case per line:  OP <decimal scalars...> <hex vectors...>
 * and prints one result line per case:  OP <hex bytes...>.  No model values appear here: the model is evaluated in Coq
 * (difftest/run_difftest.py generates the Coq data from the cases and the hardware output).
 * Every operation is the real intrinsic / real C memory access; Q6_V_vstu_variable is the REAL XNNPACK polyfill body
 * (src/xnnpack/intrinsics-polyfill.h), executed, not re-implemented. */
#include <hexagon_protos.h>
#include <hexagon_types.h>
#include <hvx_hexagon_protos.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "src/xnnpack/intrinsics-polyfill.h"

#define SENT 0xA5

static uint8_t buf[512] __attribute__((aligned(128)));
static uint8_t va[128] __attribute__((aligned(128))), vb[128] __attribute__((aligned(128))), vc[128] __attribute__((aligned(128))),
    vd[128] __attribute__((aligned(128)));
static uint8_t pw[256] __attribute__((aligned(128))), po[256] __attribute__((aligned(128)));
static char line[1 << 16];

/* memory accesses through the vector types, kept out of line: the compiler must not merge a load and a store into a memcpy
   (which would turn an aligned-type access into an unaligned one and hide the hardware behaviour under test). */
__attribute__((noinline)) static HVX_Vector ld_u(const HVX_UVector *p) { return *p; }
__attribute__((noinline)) static HVX_Vector ld_a(const HVX_Vector *p) { return *p; }
__attribute__((noinline)) static void st_u(HVX_UVector *p, HVX_Vector v) { *p = v; }
__attribute__((noinline)) static void st_a(HVX_Vector *p, HVX_Vector v) { *p = v; }

/* v1.7.0: the idiom `*((HVX_UVector *) ptr)` with the element pointer types of the new contracts (int8_t, uint16_t, uint32_t, uint64_t) */
__attribute__((noinline)) static HVX_Vector ld_u_i8(const int8_t *p) { return *((const HVX_UVector *)p); }
__attribute__((noinline)) static HVX_Vector ld_u_u16(const uint16_t *p) { return *((const HVX_UVector *)p); }
__attribute__((noinline)) static HVX_Vector ld_u_u64(const uint64_t *p) { return *((const HVX_UVector *)p); }
__attribute__((noinline)) static HVX_Vector ld_a_i8(const int8_t *p) { return *((const HVX_Vector *)p); }
__attribute__((noinline)) static void st_u_i8(int8_t *p, HVX_Vector v) { *((HVX_UVector *)p) = v; }
__attribute__((noinline)) static void st_u_u16(uint16_t *p, HVX_Vector v) { *((HVX_UVector *)p) = v; }
__attribute__((noinline)) static void st_u_u32(uint32_t *p, HVX_Vector v) { *((HVX_UVector *)p) = v; }
__attribute__((noinline)) static void st_u_u64(uint64_t *p, HVX_Vector v) { *((HVX_UVector *)p) = v; }
static uint32_t wbuf[192] __attribute__((aligned(128)));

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
  while (fgets(line, sizeof line, in)) {
    char *p = line;
    char *op = next_tok(&p);
    if (!*op) continue;
    if (!strcmp(op, "COPY")) {
      rdhex(&p, va, 128);
      HVX_Vector t = *(HVX_Vector *)va;
      HVX_Vector u = t;
      *(HVX_Vector *)vb = u;
      outhex(op, vb, 128);
    } else if (!strcmp(op, "COPYP")) {
      rdhex(&p, pw, 256);
      HVX_VectorPair t = *(HVX_VectorPair *)pw;
      HVX_VectorPair u = t;
      *(HVX_VectorPair *)po = u;
      outhex(op, po, 256);
    } else if (!strcmp(op, "SPLAT")) {
      int rt = (int)strtoll(next_tok(&p), 0, 10);
      *(HVX_Vector *)vb = Q6_V_vsplat_R(rt);
      outhex(op, vb, 128);
    } else if (!strcmp(op, "AND") || !strcmp(op, "OR")) {
      rdhex(&p, va, 128); rdhex(&p, vb, 128);
      HVX_Vector a = *(HVX_Vector *)va, b = *(HVX_Vector *)vb;
      *(HVX_Vector *)vc = op[0] == 'A' ? Q6_V_vand_VV(a, b) : Q6_V_vor_VV(a, b);
      outhex(op, vc, 128);
    } else if (!strcmp(op, "ROR")) {
      int rt = (int)strtoll(next_tok(&p), 0, 10);
      rdhex(&p, va, 128);
      *(HVX_Vector *)vb = Q6_V_vror_VR(*(HVX_Vector *)va, rt);
      outhex(op, vb, 128);
    } else if (!strcmp(op, "SHUFF")) {
      int rt = (int)strtoll(next_tok(&p), 0, 10);
      rdhex(&p, va, 128); rdhex(&p, vb, 128);
      HVX_VectorPair r = Q6_W_vshuff_VVR(*(HVX_Vector *)va, *(HVX_Vector *)vb, rt);
      *(HVX_VectorPair *)po = r;
      outhex(op, po, 256);
    } else if (!strcmp(op, "LOHI")) {
      rdhex(&p, pw, 256);
      HVX_VectorPair w = *(HVX_VectorPair *)pw;
      *(HVX_Vector *)vb = Q6_V_lo_W(w);
      *(HVX_Vector *)vc = Q6_V_hi_W(w);
      memcpy(po, vb, 128); memcpy(po + 128, vc, 128);
      outhex(op, po, 256);
    } else if (!strcmp(op, "LUT")) {
      int rt = (int)strtoll(next_tok(&p), 0, 10);
      rdhex(&p, va, 128); rdhex(&p, vb, 128);
      *(HVX_Vector *)vc = Q6_Vb_vlut32_VbVbR(*(HVX_Vector *)va, *(HVX_Vector *)vb, rt);
      outhex(op, vc, 128);
    } else if (!strcmp(op, "LUTOR")) {
      int rt = (int)strtoll(next_tok(&p), 0, 10);
      rdhex(&p, va, 128); rdhex(&p, vb, 128); rdhex(&p, vc, 128);
      *(HVX_Vector *)vd = Q6_Vb_vlut32or_VbVbVbR(*(HVX_Vector *)va, *(HVX_Vector *)vb, *(HVX_Vector *)vc, rt);
      outhex(op, vd, 128);
    } else if (!strcmp(op, "LOADU") || !strcmp(op, "LOADA")) {
      /* LOADU off buf384 : HVX_UVector load at buf+off ; LOADA: HVX_Vector (aligned type) load at buf+off */
      int off = atoi(next_tok(&p));
      uint8_t *src = buf + 128;  /* 128-byte aligned base: the low 7 address bits of src+off are off mod 128 */
      memset(buf, SENT, sizeof buf);
      rdhex(&p, src, 384);
      HVX_Vector lv = op[4] == 'U' ? ld_u((const HVX_UVector *)(src + off)) : ld_a((const HVX_Vector *)(src + off));
      *(HVX_Vector *)vb = lv;
      printf("%s %d ", op, (int)(((uintptr_t)(src + off)) & 127));
      for (int i = 0; i < 128; i++) printf("%02x", vb[i]);
      printf("\n");
    } else if (!strcmp(op, "STOREU") || !strcmp(op, "STOREA")) {
      int off = atoi(next_tok(&p));
      rdhex(&p, va, 128);
      uint8_t *dst = buf + 128;
      memset(buf, SENT, sizeof buf);
      HVX_Vector sv = *(HVX_Vector *)va;
      if (op[5] == 'U') st_u((HVX_UVector *)(dst + off), sv);
      else st_a((HVX_Vector *)(dst + off), sv);
      printf("%s %d ", op, (int)(((uintptr_t)(dst + off)) & 127));
      for (int i = 0; i < 384; i++) printf("%02x", dst[i]);
      printf("\n");
    } else if (!strcmp(op, "VSTU")) {
      int off = atoi(next_tok(&p));
      int n = atoi(next_tok(&p));
      rdhex(&p, va, 128);
      uint8_t *dst = buf + 128;
      memset(buf, SENT, sizeof buf);
      Q6_V_vstu_variable(dst + off, (uint32_t)n, *(HVX_Vector *)va);
      printf("%s %d ", op, (int)(((uintptr_t)(dst + off)) & 127));
      for (int i = 0; i < 384; i++) printf("%02x", dst[i]);
      printf("\n");
    } else if (!strcmp(op, "VMAXB") || !strcmp(op, "VMINB") || !strcmp(op, "VMAXUB") || !strcmp(op, "VMINUB")) {
      /* v1.7.0: byte-lane max / min (signed: Q6_Vb_*, unsigned: Q6_Vub_*) */
      rdhex(&p, va, 128); rdhex(&p, vb, 128);
      HVX_Vector a = *(HVX_Vector *)va, b = *(HVX_Vector *)vb, r;
      if (!strcmp(op, "VMAXB")) r = Q6_Vb_vmax_VbVb(a, b);
      else if (!strcmp(op, "VMINB")) r = Q6_Vb_vmin_VbVb(a, b);
      else if (!strcmp(op, "VMAXUB")) r = Q6_Vub_vmax_VubVub(a, b);
      else r = Q6_Vub_vmin_VubVub(a, b);
      *(HVX_Vector *)vc = r;
      outhex(op, vc, 128);
    } else if (!strcmp(op, "SPLATB")) {
      int rt = (int)strtoll(next_tok(&p), 0, 10);
      *(HVX_Vector *)vb = Q6_Vb_vsplat_R(rt);
      outhex(op, vb, 128);
    } else if (!strncmp(op, "LOADU_", 6) || !strncmp(op, "LOADA_", 6)) {
      /* v1.7.0: loads through int8_t / uint16_t / uint64_t pointers; LOADU_<T> unaligned type, LOADA_S8 aligned type */
      int off = atoi(next_tok(&p));
      uint8_t *src = buf + 128;
      memset(buf, SENT, sizeof buf);
      rdhex(&p, src, 384);
      HVX_Vector lv;
      if (!strcmp(op, "LOADU_S8")) lv = ld_u_i8((const int8_t *)(src + off));
      else if (!strcmp(op, "LOADU_U16")) lv = ld_u_u16((const uint16_t *)(src + off));
      else if (!strcmp(op, "LOADU_U64")) lv = ld_u_u64((const uint64_t *)(src + off));
      else if (!strcmp(op, "LOADA_S8")) lv = ld_a_i8((const int8_t *)(src + off));
      else { fprintf(stderr, "unknown op %s\n", op); return 3; }
      *(HVX_Vector *)vb = lv;
      printf("%s %d ", op, (int)(((uintptr_t)(src + off)) & 127));
      for (int i = 0; i < 128; i++) printf("%02x", vb[i]);
      printf("\n");
    } else if (!strncmp(op, "STOREU_", 7) && strcmp(op, "STOREU_W")) {
      int off = atoi(next_tok(&p));
      rdhex(&p, va, 128);
      uint8_t *dst = buf + 128;
      memset(buf, SENT, sizeof buf);
      HVX_Vector sv = *(HVX_Vector *)va;
      if (!strcmp(op, "STOREU_S8")) st_u_i8((int8_t *)(dst + off), sv);
      else if (!strcmp(op, "STOREU_U16")) st_u_u16((uint16_t *)(dst + off), sv);
      else if (!strcmp(op, "STOREU_U64")) st_u_u64((uint64_t *)(dst + off), sv);
      else { fprintf(stderr, "unknown op %s\n", op); return 3; }
      printf("%s %d ", op, (int)(((uintptr_t)(dst + off)) & 127));
      for (int i = 0; i < 384; i++) printf("%02x", dst[i]);
      printf("\n");
    } else if (!strcmp(op, "STOREU_W") || !strcmp(op, "VSTU_W")) {
      /* v1.7.0: a genuine uint32_t buffer (192 words, sentinel 0xA5A5A5A5), word offset offw from the 128-byte aligned word 32;
         STOREU_W = full store through uint32_t *, VSTU_W = the ORIGINAL XNNPACK polyfill Q6_V_vstu_variable with a uint32_t * address and
         n bytes; the whole buffer is printed word by word */
      int offw = atoi(next_tok(&p));
      int n = !strcmp(op, "VSTU_W") ? atoi(next_tok(&p)) : 128;
      rdhex(&p, va, 128);
      for (int i = 0; i < 192; i++) wbuf[i] = 0xA5A5A5A5u;
      uint32_t *dstw = wbuf + 32 + offw;
      if (!strcmp(op, "VSTU_W")) Q6_V_vstu_variable(dstw, (uint32_t)n, *(HVX_Vector *)va);
      else st_u_u32(dstw, *(HVX_Vector *)va);
      printf("%s %d ", op, (int)(((uintptr_t)dstw) & 127));
      for (int i = 0; i < 192; i++) printf("%08x", (unsigned)wbuf[i]);
      printf("\n");
    } else if (!strcmp(op, "ARCH")) {
      printf("ARCH hvx_arch=%d hvx_len=%d\n", (int)__HVX_ARCH__, (int)__HVX_LENGTH__);
    } else {
      fprintf(stderr, "unknown op %s\n", op);
      return 3;
    }
  }
  return 0;
}
