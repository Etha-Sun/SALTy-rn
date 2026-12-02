// Copyright 2026 Google LLC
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
  for (; k >= 128; k -= 128) {
    const HVX_Vector v0 = *((const HVX_UVector*) w0);
    const HVX_Vector v1 = *((const HVX_UVector*) w1);
    const HVX_Vector v2 = *((const HVX_UVector*) w2);
    const HVX_Vector v3 = *((const HVX_UVector*) w3);
    const HVX_Vector v4 = *((const HVX_UVector*) w4);
    const HVX_Vector v5 = *((const HVX_UVector*) w5);
    const HVX_Vector v6 = *((const HVX_UVector*) w6);
    const HVX_Vector v7 = *((const HVX_UVector*) w7);

    const HVX_VectorPair p1_0 = Q6_W_vshuff_VVR(v1, v0, 8);
    const HVX_Vector a1_0 = Q6_V_lo_W(p1_0);
    const HVX_Vector a1_1 = Q6_V_hi_W(p1_0);
    const HVX_VectorPair p1_2 = Q6_W_vshuff_VVR(v3, v2, 8);
    const HVX_Vector a1_2 = Q6_V_lo_W(p1_2);
    const HVX_Vector a1_3 = Q6_V_hi_W(p1_2);
    const HVX_VectorPair p1_4 = Q6_W_vshuff_VVR(v5, v4, 8);
    const HVX_Vector a1_4 = Q6_V_lo_W(p1_4);
    const HVX_Vector a1_5 = Q6_V_hi_W(p1_4);
    const HVX_VectorPair p1_6 = Q6_W_vshuff_VVR(v7, v6, 8);
    const HVX_Vector a1_6 = Q6_V_lo_W(p1_6);
    const HVX_Vector a1_7 = Q6_V_hi_W(p1_6);
    const HVX_VectorPair p2_0 = Q6_W_vshuff_VVR(a1_2, a1_0, 16);
    const HVX_Vector a2_0 = Q6_V_lo_W(p2_0);
    const HVX_Vector a2_2 = Q6_V_hi_W(p2_0);
    const HVX_VectorPair p2_1 = Q6_W_vshuff_VVR(a1_3, a1_1, 16);
    const HVX_Vector a2_1 = Q6_V_lo_W(p2_1);
    const HVX_Vector a2_3 = Q6_V_hi_W(p2_1);
    const HVX_VectorPair p2_4 = Q6_W_vshuff_VVR(a1_6, a1_4, 16);
    const HVX_Vector a2_4 = Q6_V_lo_W(p2_4);
    const HVX_Vector a2_6 = Q6_V_hi_W(p2_4);
    const HVX_VectorPair p2_5 = Q6_W_vshuff_VVR(a1_7, a1_5, 16);
    const HVX_Vector a2_5 = Q6_V_lo_W(p2_5);
    const HVX_Vector a2_7 = Q6_V_hi_W(p2_5);
    const HVX_VectorPair p3_0 = Q6_W_vshuff_VVR(a2_4, a2_0, 32);
    const HVX_Vector a3_0 = Q6_V_lo_W(p3_0);
    const HVX_Vector a3_4 = Q6_V_hi_W(p3_0);
    const HVX_VectorPair p3_1 = Q6_W_vshuff_VVR(a2_5, a2_1, 32);
    const HVX_Vector a3_1 = Q6_V_lo_W(p3_1);
    const HVX_Vector a3_5 = Q6_V_hi_W(p3_1);
    const HVX_VectorPair p3_2 = Q6_W_vshuff_VVR(a2_6, a2_2, 32);
    const HVX_Vector a3_2 = Q6_V_lo_W(p3_2);
    const HVX_Vector a3_6 = Q6_V_hi_W(p3_2);
    const HVX_VectorPair p3_3 = Q6_W_vshuff_VVR(a2_7, a2_3, 32);
    const HVX_Vector a3_3 = Q6_V_lo_W(p3_3);
    const HVX_Vector a3_7 = Q6_V_hi_W(p3_3);
    const HVX_VectorPair p4_0 = Q6_W_vshuff_VVR(a3_1, a3_0, 64);
    const HVX_Vector a4_0 = Q6_V_lo_W(p4_0);
    const HVX_Vector a4_1 = Q6_V_hi_W(p4_0);
    const HVX_VectorPair p4_2 = Q6_W_vshuff_VVR(a3_3, a3_2, 64);
    const HVX_Vector a4_2 = Q6_V_lo_W(p4_2);
    const HVX_Vector a4_3 = Q6_V_hi_W(p4_2);
    const HVX_VectorPair p4_4 = Q6_W_vshuff_VVR(a3_5, a3_4, 64);
    const HVX_Vector a4_4 = Q6_V_lo_W(p4_4);
    const HVX_Vector a4_5 = Q6_V_hi_W(p4_4);
    const HVX_VectorPair p4_6 = Q6_W_vshuff_VVR(a3_7, a3_6, 64);
    const HVX_Vector a4_6 = Q6_V_lo_W(p4_6);
    const HVX_Vector a4_7 = Q6_V_hi_W(p4_6);

    *((HVX_UVector*) (out + 0)) = a4_0;
    *((HVX_UVector*) (out + 512)) = a4_1;
    *((HVX_UVector*) (out + 128)) = a4_2;
    *((HVX_UVector*) (out + 640)) = a4_3;
    *((HVX_UVector*) (out + 256)) = a4_4;
    *((HVX_UVector*) (out + 768)) = a4_5;
    *((HVX_UVector*) (out + 384)) = a4_6;
    *((HVX_UVector*) (out + 896)) = a4_7;

    w0 += 128;
    w1 += 128;
    w2 += 128;
    w3 += 128;
    w4 += 128;
    w5 += 128;
    w6 += 128;
    w7 += 128;
    out += 1024;
  }

  // KC main loop multiple of 8x8: one broadcast 64-bit slot per row
  for (; k >= 8; k -= 8) {
    {
      const uint64_t vx0 = unaligned_load_u64(w0);
      const HVX_VectorPair vp0 = Q6_W_vshuff_VVR(Q6_V_vsplat_R((int) (uint32_t) (vx0 >> 32)), Q6_V_vsplat_R((int) (uint32_t) vx0), 4);
      Q6_V_vstu_variable(out + 0, 8, Q6_V_lo_W(vp0));
    }
    {
      const uint64_t vx1 = unaligned_load_u64(w1);
      const HVX_VectorPair vp1 = Q6_W_vshuff_VVR(Q6_V_vsplat_R((int) (uint32_t) (vx1 >> 32)), Q6_V_vsplat_R((int) (uint32_t) vx1), 4);
      Q6_V_vstu_variable(out + 8, 8, Q6_V_lo_W(vp1));
    }
    {
      const uint64_t vx2 = unaligned_load_u64(w2);
      const HVX_VectorPair vp2 = Q6_W_vshuff_VVR(Q6_V_vsplat_R((int) (uint32_t) (vx2 >> 32)), Q6_V_vsplat_R((int) (uint32_t) vx2), 4);
      Q6_V_vstu_variable(out + 16, 8, Q6_V_lo_W(vp2));
    }
    {
      const uint64_t vx3 = unaligned_load_u64(w3);
      const HVX_VectorPair vp3 = Q6_W_vshuff_VVR(Q6_V_vsplat_R((int) (uint32_t) (vx3 >> 32)), Q6_V_vsplat_R((int) (uint32_t) vx3), 4);
      Q6_V_vstu_variable(out + 24, 8, Q6_V_lo_W(vp3));
    }
    {
      const uint64_t vx4 = unaligned_load_u64(w4);
      const HVX_VectorPair vp4 = Q6_W_vshuff_VVR(Q6_V_vsplat_R((int) (uint32_t) (vx4 >> 32)), Q6_V_vsplat_R((int) (uint32_t) vx4), 4);
      Q6_V_vstu_variable(out + 32, 8, Q6_V_lo_W(vp4));
    }
    {
      const uint64_t vx5 = unaligned_load_u64(w5);
      const HVX_VectorPair vp5 = Q6_W_vshuff_VVR(Q6_V_vsplat_R((int) (uint32_t) (vx5 >> 32)), Q6_V_vsplat_R((int) (uint32_t) vx5), 4);
      Q6_V_vstu_variable(out + 40, 8, Q6_V_lo_W(vp5));
    }
    {
      const uint64_t vx6 = unaligned_load_u64(w6);
      const HVX_VectorPair vp6 = Q6_W_vshuff_VVR(Q6_V_vsplat_R((int) (uint32_t) (vx6 >> 32)), Q6_V_vsplat_R((int) (uint32_t) vx6), 4);
      Q6_V_vstu_variable(out + 48, 8, Q6_V_lo_W(vp6));
    }
    {
      const uint64_t vx7 = unaligned_load_u64(w7);
      const HVX_VectorPair vp7 = Q6_W_vshuff_VVR(Q6_V_vsplat_R((int) (uint32_t) (vx7 >> 32)), Q6_V_vsplat_R((int) (uint32_t) vx7), 4);
      Q6_V_vstu_variable(out + 56, 8, Q6_V_lo_W(vp7));
    }
    w0 += 8;
    w1 += 8;
    w2 += 8;
    w3 += 8;
    w4 += 8;
    w5 += 8;
    w6 += 8;
    w7 += 8;
    out += 64;
  }

  // KC remainder of 1..7
  if (k != 0) {
    assert(k >= 1 && k <= 7);
    {
      const uint64_t vx0 = safe_load_u64(w0, k);
      const HVX_VectorPair vp0 = Q6_W_vshuff_VVR(Q6_V_vsplat_R((int) (uint32_t) (vx0 >> 32)), Q6_V_vsplat_R((int) (uint32_t) vx0), 4);
      Q6_V_vstu_variable(out + 0, 8, Q6_V_lo_W(vp0));
    }
    {
      const uint64_t vx1 = safe_load_u64(w1, k);
      const HVX_VectorPair vp1 = Q6_W_vshuff_VVR(Q6_V_vsplat_R((int) (uint32_t) (vx1 >> 32)), Q6_V_vsplat_R((int) (uint32_t) vx1), 4);
      Q6_V_vstu_variable(out + 8, 8, Q6_V_lo_W(vp1));
    }
    {
      const uint64_t vx2 = safe_load_u64(w2, k);
      const HVX_VectorPair vp2 = Q6_W_vshuff_VVR(Q6_V_vsplat_R((int) (uint32_t) (vx2 >> 32)), Q6_V_vsplat_R((int) (uint32_t) vx2), 4);
      Q6_V_vstu_variable(out + 16, 8, Q6_V_lo_W(vp2));
    }
    {
      const uint64_t vx3 = safe_load_u64(w3, k);
      const HVX_VectorPair vp3 = Q6_W_vshuff_VVR(Q6_V_vsplat_R((int) (uint32_t) (vx3 >> 32)), Q6_V_vsplat_R((int) (uint32_t) vx3), 4);
      Q6_V_vstu_variable(out + 24, 8, Q6_V_lo_W(vp3));
    }
    {
      const uint64_t vx4 = safe_load_u64(w4, k);
      const HVX_VectorPair vp4 = Q6_W_vshuff_VVR(Q6_V_vsplat_R((int) (uint32_t) (vx4 >> 32)), Q6_V_vsplat_R((int) (uint32_t) vx4), 4);
      Q6_V_vstu_variable(out + 32, 8, Q6_V_lo_W(vp4));
    }
    {
      const uint64_t vx5 = safe_load_u64(w5, k);
      const HVX_VectorPair vp5 = Q6_W_vshuff_VVR(Q6_V_vsplat_R((int) (uint32_t) (vx5 >> 32)), Q6_V_vsplat_R((int) (uint32_t) vx5), 4);
      Q6_V_vstu_variable(out + 40, 8, Q6_V_lo_W(vp5));
    }
    {
      const uint64_t vx6 = safe_load_u64(w6, k);
      const HVX_VectorPair vp6 = Q6_W_vshuff_VVR(Q6_V_vsplat_R((int) (uint32_t) (vx6 >> 32)), Q6_V_vsplat_R((int) (uint32_t) vx6), 4);
      Q6_V_vstu_variable(out + 48, 8, Q6_V_lo_W(vp6));
    }
    {
      const uint64_t vx7 = safe_load_u64(w7, k);
      const HVX_VectorPair vp7 = Q6_W_vshuff_VVR(Q6_V_vsplat_R((int) (uint32_t) (vx7 >> 32)), Q6_V_vsplat_R((int) (uint32_t) vx7), 4);
      Q6_V_vstu_variable(out + 56, 8, Q6_V_lo_W(vp7));
    }
    w0 += k;
    w1 += k;
    w2 += k;
    w3 += k;
    w4 += k;
    w5 += k;
    w6 += k;
    w7 += k;
    out += 64;
  }

  return out;
}

// Writes the first nwords (1..8) words of the bias header, little endian.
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


void xnn_x8_packw_gemm_goi_ukernel_x8c8__hvx(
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

    weights = (const int8_t*)((uintptr_t) weights + nc * kc);
    g -= 1;  /* R15: moved from the do-while condition */
  } while (g != 0);
}
