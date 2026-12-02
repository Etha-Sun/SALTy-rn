/* Hardware side of the AvxModel.v differential test: reads cases ("fn v1 v2 ..."), recomputes them with the REAL
   x86 intrinsics (SSE4.1/AVX2), prints "fn out1 out2 ...". gcc -O1 -mavx2 -msse4.1 */
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
/* the ORIGINAL XNNPACK helper bodies (unaligned_store_u32/u16) are compiled from the package copy of src/xnnpack/unaligned.h;
   run.py passes its path as UNALIGNED_H and checks it is byte-identical to the pinned XNNPACK header */
#ifndef UNALIGNED_H
#error "UNALIGNED_H must name the original xnnpack/unaligned.h"
#endif
#include UNALIGNED_H

typedef long long ll;
static void pw(const uint32_t *w, int n) { for (int i = 0; i < n; i++) printf(" %u", w[i]); }
static void pbs(const uint8_t *b, int n) { for (int i = 0; i < n; i++) printf(" %d", (int8_t)b[i]); }
static void pbu(const uint8_t *b, int n) { for (int i = 0; i < n; i++) printf(" %d", b[i]); }
static __m256i L256(const ll *c) { uint32_t w[8]; for (int i = 0; i < 8; i++) w[i] = (uint32_t)c[i]; return _mm256_loadu_si256((const __m256i *)w); }
static __m128i L128(const ll *c) { uint32_t w[4]; for (int i = 0; i < 4; i++) w[i] = (uint32_t)c[i]; return _mm_loadu_si128((const __m128i *)w); }
static void P256(__m256i v) { uint32_t w[8]; _mm256_storeu_si256((__m256i *)w, v); pw(w, 8); }
static void P128(__m128i v) { uint32_t w[4]; _mm_storeu_si128((__m128i *)w, v); pw(w, 4); }

#define R4(M, b) M(b) M(b + 1) M(b + 2) M(b + 3)
#define R16(M, b) R4(M, b) R4(M, b + 4) R4(M, b + 8) R4(M, b + 12)
#define R64(M, b) R16(M, b) R16(M, b + 16) R16(M, b + 32) R16(M, b + 48)

int main(void) {
  char fn[64];
  while (scanf("%63s", fn) == 1) {
    int n;
    ll c[128];
    if (scanf("%d", &n) != 1) return 2;
    for (int i = 0; i < n; i++) if (scanf("%lld", &c[i]) != 1) return 2;
    printf("%s", fn);
    if (!strcmp(fn, "set1_epi8")) P256(_mm256_set1_epi8((char)c[0]));
    else if (!strcmp(fn, "loadu_i256") || !strcmp(fn, "loadu_i128")) {
      /* c[0] = byte offset, c[1..] = byte values (signed or unsigned) */
      uint8_t buf[96]; for (int i = 1; i < n; i++) buf[i - 1] = (uint8_t)c[i];
      if (!strcmp(fn, "loadu_i256")) P256(_mm256_loadu_si256((const __m256i *)(buf + c[0])));
      else P128(_mm_loadu_si128((const __m128i *)(buf + c[0])));
    }
    else if (!strcmp(fn, "max_epi8_256")) P256(_mm256_max_epi8(L256(c), L256(c + 8)));
    else if (!strcmp(fn, "min_epi8_256")) P256(_mm256_min_epi8(L256(c), L256(c + 8)));
    else if (!strcmp(fn, "max_epu8_256")) P256(_mm256_max_epu8(L256(c), L256(c + 8)));
    else if (!strcmp(fn, "min_epu8_256")) P256(_mm256_min_epu8(L256(c), L256(c + 8)));
    else if (!strcmp(fn, "max_epi8_128")) P128(_mm_max_epi8(L128(c), L128(c + 4)));
    else if (!strcmp(fn, "min_epi8_128")) P128(_mm_min_epi8(L128(c), L128(c + 4)));
    else if (!strcmp(fn, "max_epu8_128")) P128(_mm_max_epu8(L128(c), L128(c + 4)));
    else if (!strcmp(fn, "min_epu8_128")) P128(_mm_min_epu8(L128(c), L128(c + 4)));
    else if (!strcmp(fn, "cast256_128")) P128(_mm256_castsi256_si128(L256(c)));
    else if (!strcmp(fn, "store_bytes_s") || !strcmp(fn, "store_bytes_u")) {
      /* c[0] = n bytes, c[1..9] = the 8 words of a __m256i */
      uint8_t buf[32]; _mm256_storeu_si256((__m256i *)buf, L256(c + 1));
      if (!strcmp(fn, "store_bytes_s")) pbs(buf, (int)c[0]); else pbu(buf, (int)c[0]);
    }
    else if (!strncmp(fn, "unaligned_store_u32_", 20) || !strncmp(fn, "unaligned_store_u16_", 20)) {
      /* c[0] = value, c[1] = byte offset in a 24-byte buffer pre-filled with a sentinel pattern.
         Executes the original unaligned_store_u32 / unaligned_store_u16 body, prints the written bytes (4 / 2),
         and fails (exit 5) if any byte outside the written range changed. */
      int w = fn[17] == '3' ? 4 : 2, off = (int)c[1];
      uint8_t buf[24], ref[24];
      for (int i = 0; i < 24; i++) buf[i] = ref[i] = (uint8_t)(0xA5 ^ (i * 37));
      if (w == 4) unaligned_store_u32(buf + off, (uint32_t)c[0]); else unaligned_store_u16(buf + off, (uint16_t)c[0]);
      for (int i = 0; i < 24; i++) if ((i < off || i >= off + w) && buf[i] != ref[i]) return 5;
      if (fn[20] == 's') pbs(buf + off, w); else pbu(buf + off, w);
    }
    else if (!strcmp(fn, "unpackhi_epi64")) P128(_mm_unpackhi_epi64(L128(c), L128(c + 4)));
    else if (!strcmp(fn, "srli_epi64")) {
      __m128i v = L128(c + 1), r = v;
      switch (c[0]) {
#define C(k) case k: r = _mm_srli_epi64(v, k); break;
        R64(C, 0)
#undef C
        case 64: r = _mm_srli_epi64(v, 64); break;
        case 65: r = _mm_srli_epi64(v, 65); break;
        default: return 3;
      }
      P128(r);
    }
    else if (!strcmp(fn, "srli_epi32")) {
      __m128i v = L128(c + 1), r = v;
      switch (c[0]) {
#define C(k) case k: r = _mm_srli_epi32(v, k); break;
        R16(C, 0) R16(C, 16)
#undef C
        case 32: r = _mm_srli_epi32(v, 32); break;
        case 33: r = _mm_srli_epi32(v, 33); break;
        default: return 3;
      }
      P128(r);
    }
    else if (!strcmp(fn, "cvtsi128_si32")) printf(" %d", _mm_cvtsi128_si32(L128(c)));
    else return 4;
    printf("\n");
  }
  return 0;
}
