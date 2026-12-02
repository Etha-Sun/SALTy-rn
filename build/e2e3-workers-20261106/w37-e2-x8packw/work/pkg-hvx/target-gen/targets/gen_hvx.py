#!/usr/bin/env python3
"""Generates impl/x8-packw-x8c8-gemm-goi-hvx.c (the HVX target). The generated file is the artefact that is frozen;
this script only avoids typing errors in the unrolled code. Not part of the proof package."""
import sys

rows = range(8)
# --- 4-stage vshuff network (found by probes/vshuff_search.py): (rt, c) per stage; pairs (i, i | 1 << c)
stages = [(8, 0), (16, 1), (32, 2), (64, 0)]
m_of_reg = [0, 4, 1, 5, 2, 6, 3, 7]


def network():
    out = []
    cur = ['v%d' % i for i in rows]
    for s, (rt, c) in enumerate(stages, 1):
        nxt = [None] * 8
        for i in rows:
            if (i >> c) & 1:
                continue
            j = i | (1 << c)
            p = 'p%d_%d' % (s, i)
            out.append('    const HVX_VectorPair %s = Q6_W_vshuff_VVR(%s, %s, %d);' % (p, cur[j], cur[i], rt))
            nxt[i] = 'a%d_%d' % (s, i)
            nxt[j] = 'a%d_%d' % (s, j)
            out.append('    const HVX_Vector %s = Q6_V_lo_W(%s);' % (nxt[i], p))
            out.append('    const HVX_Vector %s = Q6_V_hi_W(%s);' % (nxt[j], p))
        cur = nxt
    return out, cur


def slot_stores(load_expr, dst_expr, nslots, indent='    '):
    """One 64-bit slot per row: broadcast = low half of vshuff(splat(hi32), splat(lo32), 4) (the HVX counterpart of
    _mm256_set1_epi64x), stored with a partial 8-byte vector store (the counterpart of the blend + store)."""
    L = []
    for n in range(nslots):
        L.append(indent + '{')
        L.append(indent + '  const uint64_t vx%d = %s;' % (n, load_expr(n)))
        L.append(indent + '  const HVX_VectorPair vp%d = Q6_W_vshuff_VVR(Q6_V_vsplat_R((int) (uint32_t) (vx%d >> 32)), Q6_V_vsplat_R((int) (uint32_t) vx%d), 4);' % (n, n, n))
        L.append(indent + '  Q6_V_vstu_variable(%s, 8, Q6_V_lo_W(vp%d));' % (dst_expr(n), n))
        L.append(indent + '}')
    return L


net, final = network()
P = []
P.append('''// Copyright 2026 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.

#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#include <hexagon_protos.h>
#include <hexagon_types.h>
#include <hvx_hexagon_protos.h>

#include "src/xnnpack/common.h"
#include "src/xnnpack/intrinsics-polyfill.h"
#include "src/xnnpack/packw.h"
#include "src/xnnpack/unaligned.h"


XNN_INLINE static uint64_t safe_load_u64(const void* address, size_t n) {
  uint64_t value = 0;
  assert(n <= sizeof(uint64_t));
  const uint8_t* bytes = (const uint8_t*) address;
  for (size_t i = 0; i < n; ++i) {
    value |= (uint64_t) bytes[i] << (i * 8);
  }
  return value;
}


// Packs the K dimension of 8 rows into the x8c8 layout: for every 8-byte group
// kb of the rows, 64 bytes out[kb * 64 + n * 8 + j] = w_n[kb * 8 + j]; a final
// group of 1..7 bytes is zero padded to 8 bytes. Returns the advanced output.
// [VEKTO-V-candidate] This is the K loop that the x86 kernel duplicates for the
// NC main block and the NC remainder block; it is shared here.
XNN_INLINE static int8_t* xnn_x8c8_pack_k__hvx(
  const int8_t* w0,
  const int8_t* w1,
  const int8_t* w2,
  const int8_t* w3,
  const int8_t* w4,
  const int8_t* w5,
  const int8_t* w6,
  const int8_t* w7,
  size_t kc,
  int8_t* out)
{
  size_t k = kc;
  // KC main loop multiple of 8x128: 16 vshuff transpose the 8 rows of 16
  // 8-byte groups into 8 output vectors.
  for (; k >= 128; k -= 128) {''')
for i in rows:
    P.append('    const HVX_Vector v%d = *((const HVX_UVector*) w%d);' % (i, i))
P.append('')
P.extend(net)
P.append('')
for r in rows:
    P.append('    *((HVX_UVector*) (out + %d)) = %s;' % (128 * m_of_reg[r], final[r]))
P.append('')
for i in rows:
    P.append('    w%d += 128;' % i)
P.append('    out += 1024;')
P.append('  }')
P.append('')
P.append('  // KC main loop multiple of 8x8: one broadcast 64-bit slot per row')
P.append('  for (; k >= 8; k -= 8) {')
P.extend(slot_stores(lambda n: 'unaligned_load_u64(w%d)' % n, lambda n: 'out + %d' % (8 * n), 8))
for i in rows:
    P.append('    w%d += 8;' % i)
P.append('    out += 64;')
P.append('  }')
P.append('')
P.append('  // KC remainder of 1..7')
P.append('  if (k != 0) {')
P.append('    assert(k >= 1 && k <= 7);')
P.extend(slot_stores(lambda n: 'safe_load_u64(w%d, k)' % n, lambda n: 'out + %d' % (8 * n), 8))
for i in rows:
    P.append('    w%d += k;' % i)
P.append('    out += 64;')
P.append('  }')
P.append('')
P.append('  return out;')
P.append('}')
P.append('')
P.append('''// Writes the first nwords (1..8) words of the bias header, little endian.
XNN_INLINE static void xnn_x8c8_copy_bias__hvx(int8_t* out, const uint32_t* b, size_t nwords)
{
  for (size_t nb = 0; nb < nwords; ++nb) {
    unaligned_store_u32(out + nb * sizeof(uint32_t), b[nb]);
  }
}

// Zeroes the 32 byte bias header.
XNN_INLINE static void xnn_x8c8_zero_bias__hvx(int8_t* out)
{
  Q6_V_vstu_variable(out, 32, Q6_V_vsplat_R(0));
}

''')
P.append('''void xnn_x8_packw_gemm_goi_ukernel_x8c8__hvx(
  size_t g,
  size_t nc,
  size_t kc,
  size_t nr,
  size_t kr,
  size_t sr,
  const int8_t* weights,
  const uint32_t* bias,
  const void* scale,
  int8_t* packed_weights,
  size_t extra_bytes,
  const void* params)
{
  assert(g != 0);
  assert(nc != 0);
  assert(kc != 0);
  assert(nr == 8);
  assert(kr == 8);
  assert(sr == 1);
  assert(weights != NULL);
  assert(packed_weights != NULL);
  assert(params != NULL);

  int8_t* out = (int8_t*) packed_weights;
  const uint32_t* b = (const uint32_t*) bias;

  do {
    // NC main loop multiple of 8
    const int8_t* w0 = (const int8_t*) weights;
    size_t n = nc;
    for (;n >= 8; n -= 8) {
      const int8_t* w1 = w0 + kc;
      const int8_t* w2 = w1 + kc;
      const int8_t* w3 = w2 + kc;
      const int8_t* w4 = w3 + kc;
      const int8_t* w5 = w4 + kc;
      const int8_t* w6 = w5 + kc;
      const int8_t* w7 = w6 + kc;

      // Bias header: 8 words (32 bytes) copied word by word, or zeroed.
      if XNN_LIKELY(b != NULL) {
        xnn_x8c8_copy_bias__hvx(out, b, 8);
        b += 8;
      } else {
        xnn_x8c8_zero_bias__hvx(out);
      }
      out += 8 * sizeof(uint32_t);

      out = xnn_x8c8_pack_k__hvx(w0, w1, w2, w3, w4, w5, w6, w7, kc, out);

      out = (int8_t*) ((uintptr_t) out + extra_bytes);
      w0 = w7 + kc;
    }

    // NC remainder (1..7)
    // Same as main loop except bias is copied and w pointers are clamped
    if XNN_UNLIKELY(n != 0) {
      assert(n >= 1 && n <= 7);
      // Clamp weight pointers for NC remainder
      const int8_t* w1 = w0 + kc;
      if XNN_UNPREDICTABLE(n < 2) {
        w1 = w0;
      }
      const int8_t* w2 = w1 + kc;
      if XNN_UNPREDICTABLE(n <= 2) {
        w2 = w1;
      }
      const int8_t* w3 = w2 + kc;
      if XNN_UNPREDICTABLE(n < 4) {
        w3 = w2;
      }
      const int8_t* w4 = w3 + kc;
      if XNN_UNPREDICTABLE(n <= 4) {
        w4 = w3;
      }
      const int8_t* w5 = w4 + kc;
      if XNN_UNPREDICTABLE(n < 6) {
        w5 = w4;
      }
      const int8_t* w6 = w5 + kc;
      if XNN_UNPREDICTABLE(n <= 6) {
        w6 = w5;
      }
      const int8_t* w7 = w6 + kc;
      if XNN_UNPREDICTABLE(n < 8) {
        w7 = w6;
      }

      // Bias header: only the first n words are written when bias is given.
      if XNN_LIKELY(b != NULL) {
        xnn_x8c8_copy_bias__hvx(out, b, n);
        b += n;
      } else {
        xnn_x8c8_zero_bias__hvx(out);
      }
      out += 8 * sizeof(uint32_t);

      out = xnn_x8c8_pack_k__hvx(w0, w1, w2, w3, w4, w5, w6, w7, kc, out);

      out = (int8_t*) ((uintptr_t) out + extra_bytes);
    }

    weights = (const int8_t*)((intptr_t) weights + nc * kc);
  } while (--g != 0);
}''')
open(sys.argv[1], 'w').write('\n'.join(P) + '\n')
