#include "qcp_rvv_ptr_ops.h"  /* inserted by rvv_ptr_lower */
// Copyright 2026 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.

#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#include <riscv_vector.h>

#include "src/xnnpack/common.h"
#include "src/xnnpack/packw.h"


// One row of a K tile: reads 8 * vl consecutive bytes with one segment load and
// writes them as vl slices of 8 bytes at a stride of 64 bytes.
// [VEKTO-V-candidate] Split out of the K loop so that the vector registers live
// in a leaf function.
XNN_INLINE static void xnn_x8c8_pack_row__rvv(const int8_t* w, int8_t* out, size_t vl)
{
  vuint8m1x8_t vt;
  qcp_p_vlseg8e8_v_u8m1x8(&vt, (const uint8_t*) w, vl);
  qcp_p_vssseg8e8_v_u8m1x8((uint8_t*) out, 64, &vt, vl);
}

// One row of the final K group of 1..7 bytes: only r bytes are read, the rest of
// the 8-byte slice is zero.
XNN_INLINE static void xnn_x8c8_pack_row_tail__rvv(const int8_t* w, int8_t* out, size_t r)
{
  const size_t vl8 = 8;  // 8 <= VLMAX(e8m1) for every VLEN >= 128, i.e. what vsetvl returns for an AVL of 8
  vuint8m1_t vz;
  qcp_p_vmv_v_x_u8m1(&vz, 0, vl8);
  vuint8m1_t vr;
  qcp_p_vle8_v_u8m1_tu(&vr, &vz, (const uint8_t*) w, r);
  qcp_p_vse8_v_u8m1((uint8_t*) out, &vr, vl8);
}

// Bias header with 1..8 words: the words are loaded as 32-bit elements and
// stored as 4 * nwords bytes (no other byte of the header is written).
XNN_INLINE static void xnn_x8c8_copy_bias__rvv(int8_t* out, const uint32_t* b, size_t nwords)
{
  const size_t vlw = nwords;  // nwords <= 8 <= VLMAX(e32m2) for every VLEN >= 128
  vuint32m2_t vbw;
  qcp_p_vle32_v_u32m2(&vbw, b, vlw);
  vuint8m2_t vb;
  qcp_p_vreinterpret_v_u32m2_u8m2(&vb, &vbw);
  const size_t vlb = nwords * sizeof(uint32_t);  // <= 32 <= VLMAX(e8m2) for every VLEN >= 128
  qcp_p_vse8_v_u8m2((uint8_t*) out, &vb, vlb);
}

// Bias header without bias: 8 zero words.
XNN_INLINE static void xnn_x8c8_zero_bias__rvv(int8_t* out)
{
  const size_t vlb = 8 * sizeof(uint32_t);  // 32 <= VLMAX(e8m2) for every VLEN >= 128
  vuint8m2_t vzb;
  qcp_p_vmv_v_x_u8m2(&vzb, 0, vlb);
  qcp_p_vse8_v_u8m2((uint8_t*) out, &vzb, vlb);
}


// Packs the K dimension of 8 rows into the x8c8 layout: for every 8-byte group
// kb of the rows, 64 bytes out[kb * 64 + n * 8 + j] = w_n[kb * 8 + j]; a final
// group of 1..7 bytes is zero padded to 8 bytes. Returns the advanced output.
// [VEKTO-V-candidate] This is the K loop that the x86 kernel duplicates for the
// NC main block and the NC remainder block; it is shared here.
XNN_INLINE static int8_t* xnn_x8c8_pack_k__rvv(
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
  // KC main loop: vl groups of 8 bytes per row. One segment load per row reads
  // 8 consecutive bytes for each group, one strided segment store writes them
  // at out + 8 * n with a stride of 64 bytes.
  const size_t kgroups = kc >> 3;
  size_t d = 0;
  while (d != kgroups) {
    const size_t vl = __riscv_vsetvl_e8m1(kgroups - d);

    xnn_x8c8_pack_row__rvv(w0 + 8 * d, out + 64 * d + 0, vl);
    xnn_x8c8_pack_row__rvv(w1 + 8 * d, out + 64 * d + 8, vl);
    xnn_x8c8_pack_row__rvv(w2 + 8 * d, out + 64 * d + 16, vl);
    xnn_x8c8_pack_row__rvv(w3 + 8 * d, out + 64 * d + 24, vl);
    xnn_x8c8_pack_row__rvv(w4 + 8 * d, out + 64 * d + 32, vl);
    xnn_x8c8_pack_row__rvv(w5 + 8 * d, out + 64 * d + 40, vl);
    xnn_x8c8_pack_row__rvv(w6 + 8 * d, out + 64 * d + 48, vl);
    xnn_x8c8_pack_row__rvv(w7 + 8 * d, out + 64 * d + 56, vl);

    d += vl;
  }

  // KC remainder of 1..7: read only the remaining bytes, zero padded to 8.
  int8_t* o = out + 64 * kgroups;
  const size_t r = kc & 7;
  if (r != 0) {
    xnn_x8c8_pack_row_tail__rvv(w0 + 8 * kgroups, o + 0, r);
    xnn_x8c8_pack_row_tail__rvv(w1 + 8 * kgroups, o + 8, r);
    xnn_x8c8_pack_row_tail__rvv(w2 + 8 * kgroups, o + 16, r);
    xnn_x8c8_pack_row_tail__rvv(w3 + 8 * kgroups, o + 24, r);
    xnn_x8c8_pack_row_tail__rvv(w4 + 8 * kgroups, o + 32, r);
    xnn_x8c8_pack_row_tail__rvv(w5 + 8 * kgroups, o + 40, r);
    xnn_x8c8_pack_row_tail__rvv(w6 + 8 * kgroups, o + 48, r);
    xnn_x8c8_pack_row_tail__rvv(w7 + 8 * kgroups, o + 56, r);

    o += 64;
  }

  return o;
}

void xnn_x8_packw_gemm_goi_ukernel_x8c8__rvv(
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

  while (1) {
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

      // Bias header: 8 words (32 bytes).
      if XNN_LIKELY(b != NULL) {
        xnn_x8c8_copy_bias__rvv(out, b, 8);
        b += 8;
      } else {
        xnn_x8c8_zero_bias__rvv(out);
      }
      out += 8 * sizeof(uint32_t);

      out = xnn_x8c8_pack_k__rvv(w0, w1, w2, w3, w4, w5, w6, w7, kc, out);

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
        xnn_x8c8_copy_bias__rvv(out, b, n);
        b += n;
      } else {
        xnn_x8c8_zero_bias__rvv(out);
      }
      out += 8 * sizeof(uint32_t);

      out = xnn_x8c8_pack_k__rvv(w0, w1, w2, w3, w4, w5, w6, w7, kc, out);

      out = (int8_t*) ((uintptr_t) out + extra_bytes);
    }

    weights = (const int8_t*)((uintptr_t) weights + nc * kc);
    g -= 1;  /* R15: moved from the do-while condition */
    if (!(g != 0)) break;  /* R58: moved from the do-while condition */
  }
}
