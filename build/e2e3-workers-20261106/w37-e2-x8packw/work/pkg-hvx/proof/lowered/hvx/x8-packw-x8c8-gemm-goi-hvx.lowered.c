#include "qcp_hvx_ptr_ops.h"  /* inserted by rvv_ptr_lower */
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
    HVX_Vector v0;
    qcp_p_load_HVX_UVector_int8_t(&v0, w0);
    HVX_Vector v1;
    qcp_p_load_HVX_UVector_int8_t(&v1, w1);
    HVX_Vector v2;
    qcp_p_load_HVX_UVector_int8_t(&v2, w2);
    HVX_Vector v3;
    qcp_p_load_HVX_UVector_int8_t(&v3, w3);
    HVX_Vector v4;
    qcp_p_load_HVX_UVector_int8_t(&v4, w4);
    HVX_Vector v5;
    qcp_p_load_HVX_UVector_int8_t(&v5, w5);
    HVX_Vector v6;
    qcp_p_load_HVX_UVector_int8_t(&v6, w6);
    HVX_Vector v7;
    qcp_p_load_HVX_UVector_int8_t(&v7, w7);

    HVX_VectorPair p1_0;
    qcp_p_Q6_W_vshuff_VVR(&p1_0, &v1, &v0, 8);
    HVX_Vector a1_0;
    qcp_p_Q6_V_lo_W(&a1_0, &p1_0);
    HVX_Vector a1_1;
    qcp_p_Q6_V_hi_W(&a1_1, &p1_0);
    HVX_VectorPair p1_2;
    qcp_p_Q6_W_vshuff_VVR(&p1_2, &v3, &v2, 8);
    HVX_Vector a1_2;
    qcp_p_Q6_V_lo_W(&a1_2, &p1_2);
    HVX_Vector a1_3;
    qcp_p_Q6_V_hi_W(&a1_3, &p1_2);
    HVX_VectorPair p1_4;
    qcp_p_Q6_W_vshuff_VVR(&p1_4, &v5, &v4, 8);
    HVX_Vector a1_4;
    qcp_p_Q6_V_lo_W(&a1_4, &p1_4);
    HVX_Vector a1_5;
    qcp_p_Q6_V_hi_W(&a1_5, &p1_4);
    HVX_VectorPair p1_6;
    qcp_p_Q6_W_vshuff_VVR(&p1_6, &v7, &v6, 8);
    HVX_Vector a1_6;
    qcp_p_Q6_V_lo_W(&a1_6, &p1_6);
    HVX_Vector a1_7;
    qcp_p_Q6_V_hi_W(&a1_7, &p1_6);
    HVX_VectorPair p2_0;
    qcp_p_Q6_W_vshuff_VVR(&p2_0, &a1_2, &a1_0, 16);
    HVX_Vector a2_0;
    qcp_p_Q6_V_lo_W(&a2_0, &p2_0);
    HVX_Vector a2_2;
    qcp_p_Q6_V_hi_W(&a2_2, &p2_0);
    HVX_VectorPair p2_1;
    qcp_p_Q6_W_vshuff_VVR(&p2_1, &a1_3, &a1_1, 16);
    HVX_Vector a2_1;
    qcp_p_Q6_V_lo_W(&a2_1, &p2_1);
    HVX_Vector a2_3;
    qcp_p_Q6_V_hi_W(&a2_3, &p2_1);
    HVX_VectorPair p2_4;
    qcp_p_Q6_W_vshuff_VVR(&p2_4, &a1_6, &a1_4, 16);
    HVX_Vector a2_4;
    qcp_p_Q6_V_lo_W(&a2_4, &p2_4);
    HVX_Vector a2_6;
    qcp_p_Q6_V_hi_W(&a2_6, &p2_4);
    HVX_VectorPair p2_5;
    qcp_p_Q6_W_vshuff_VVR(&p2_5, &a1_7, &a1_5, 16);
    HVX_Vector a2_5;
    qcp_p_Q6_V_lo_W(&a2_5, &p2_5);
    HVX_Vector a2_7;
    qcp_p_Q6_V_hi_W(&a2_7, &p2_5);
    HVX_VectorPair p3_0;
    qcp_p_Q6_W_vshuff_VVR(&p3_0, &a2_4, &a2_0, 32);
    HVX_Vector a3_0;
    qcp_p_Q6_V_lo_W(&a3_0, &p3_0);
    HVX_Vector a3_4;
    qcp_p_Q6_V_hi_W(&a3_4, &p3_0);
    HVX_VectorPair p3_1;
    qcp_p_Q6_W_vshuff_VVR(&p3_1, &a2_5, &a2_1, 32);
    HVX_Vector a3_1;
    qcp_p_Q6_V_lo_W(&a3_1, &p3_1);
    HVX_Vector a3_5;
    qcp_p_Q6_V_hi_W(&a3_5, &p3_1);
    HVX_VectorPair p3_2;
    qcp_p_Q6_W_vshuff_VVR(&p3_2, &a2_6, &a2_2, 32);
    HVX_Vector a3_2;
    qcp_p_Q6_V_lo_W(&a3_2, &p3_2);
    HVX_Vector a3_6;
    qcp_p_Q6_V_hi_W(&a3_6, &p3_2);
    HVX_VectorPair p3_3;
    qcp_p_Q6_W_vshuff_VVR(&p3_3, &a2_7, &a2_3, 32);
    HVX_Vector a3_3;
    qcp_p_Q6_V_lo_W(&a3_3, &p3_3);
    HVX_Vector a3_7;
    qcp_p_Q6_V_hi_W(&a3_7, &p3_3);
    HVX_VectorPair p4_0;
    qcp_p_Q6_W_vshuff_VVR(&p4_0, &a3_1, &a3_0, 64);
    HVX_Vector a4_0;
    qcp_p_Q6_V_lo_W(&a4_0, &p4_0);
    HVX_Vector a4_1;
    qcp_p_Q6_V_hi_W(&a4_1, &p4_0);
    HVX_VectorPair p4_2;
    qcp_p_Q6_W_vshuff_VVR(&p4_2, &a3_3, &a3_2, 64);
    HVX_Vector a4_2;
    qcp_p_Q6_V_lo_W(&a4_2, &p4_2);
    HVX_Vector a4_3;
    qcp_p_Q6_V_hi_W(&a4_3, &p4_2);
    HVX_VectorPair p4_4;
    qcp_p_Q6_W_vshuff_VVR(&p4_4, &a3_5, &a3_4, 64);
    HVX_Vector a4_4;
    qcp_p_Q6_V_lo_W(&a4_4, &p4_4);
    HVX_Vector a4_5;
    qcp_p_Q6_V_hi_W(&a4_5, &p4_4);
    HVX_VectorPair p4_6;
    qcp_p_Q6_W_vshuff_VVR(&p4_6, &a3_7, &a3_6, 64);
    HVX_Vector a4_6;
    qcp_p_Q6_V_lo_W(&a4_6, &p4_6);
    HVX_Vector a4_7;
    qcp_p_Q6_V_hi_W(&a4_7, &p4_6);

    qcp_p_store_HVX_UVector_int8_t((out + 0), &a4_0);
    qcp_p_store_HVX_UVector_int8_t((out + 512), &a4_1);
    qcp_p_store_HVX_UVector_int8_t((out + 128), &a4_2);
    qcp_p_store_HVX_UVector_int8_t((out + 640), &a4_3);
    qcp_p_store_HVX_UVector_int8_t((out + 256), &a4_4);
    qcp_p_store_HVX_UVector_int8_t((out + 768), &a4_5);
    qcp_p_store_HVX_UVector_int8_t((out + 384), &a4_6);
    qcp_p_store_HVX_UVector_int8_t((out + 896), &a4_7);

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
      HVX_VectorPair vp0;
      HVX_Vector qcpv_t1;
      qcp_p_Q6_V_vsplat_R(&qcpv_t1, (int) (uint32_t) (vx0 >> 32));
      HVX_Vector qcpv_t2;
      qcp_p_Q6_V_vsplat_R(&qcpv_t2, (int) (uint32_t) vx0);
      qcp_p_Q6_W_vshuff_VVR(&vp0, &qcpv_t1, &qcpv_t2, 4);
      HVX_Vector qcpv_t3;
      qcp_p_Q6_V_lo_W(&qcpv_t3, &vp0);
      qcp_p_Q6_V_vstu_variable(out + 0, 8, &qcpv_t3);
    }
    {
      const uint64_t vx1 = unaligned_load_u64(w1);
      HVX_VectorPair vp1;
      HVX_Vector qcpv_t4;
      qcp_p_Q6_V_vsplat_R(&qcpv_t4, (int) (uint32_t) (vx1 >> 32));
      HVX_Vector qcpv_t5;
      qcp_p_Q6_V_vsplat_R(&qcpv_t5, (int) (uint32_t) vx1);
      qcp_p_Q6_W_vshuff_VVR(&vp1, &qcpv_t4, &qcpv_t5, 4);
      HVX_Vector qcpv_t6;
      qcp_p_Q6_V_lo_W(&qcpv_t6, &vp1);
      qcp_p_Q6_V_vstu_variable(out + 8, 8, &qcpv_t6);
    }
    {
      const uint64_t vx2 = unaligned_load_u64(w2);
      HVX_VectorPair vp2;
      HVX_Vector qcpv_t7;
      qcp_p_Q6_V_vsplat_R(&qcpv_t7, (int) (uint32_t) (vx2 >> 32));
      HVX_Vector qcpv_t8;
      qcp_p_Q6_V_vsplat_R(&qcpv_t8, (int) (uint32_t) vx2);
      qcp_p_Q6_W_vshuff_VVR(&vp2, &qcpv_t7, &qcpv_t8, 4);
      HVX_Vector qcpv_t9;
      qcp_p_Q6_V_lo_W(&qcpv_t9, &vp2);
      qcp_p_Q6_V_vstu_variable(out + 16, 8, &qcpv_t9);
    }
    {
      const uint64_t vx3 = unaligned_load_u64(w3);
      HVX_VectorPair vp3;
      HVX_Vector qcpv_t10;
      qcp_p_Q6_V_vsplat_R(&qcpv_t10, (int) (uint32_t) (vx3 >> 32));
      HVX_Vector qcpv_t11;
      qcp_p_Q6_V_vsplat_R(&qcpv_t11, (int) (uint32_t) vx3);
      qcp_p_Q6_W_vshuff_VVR(&vp3, &qcpv_t10, &qcpv_t11, 4);
      HVX_Vector qcpv_t12;
      qcp_p_Q6_V_lo_W(&qcpv_t12, &vp3);
      qcp_p_Q6_V_vstu_variable(out + 24, 8, &qcpv_t12);
    }
    {
      const uint64_t vx4 = unaligned_load_u64(w4);
      HVX_VectorPair vp4;
      HVX_Vector qcpv_t13;
      qcp_p_Q6_V_vsplat_R(&qcpv_t13, (int) (uint32_t) (vx4 >> 32));
      HVX_Vector qcpv_t14;
      qcp_p_Q6_V_vsplat_R(&qcpv_t14, (int) (uint32_t) vx4);
      qcp_p_Q6_W_vshuff_VVR(&vp4, &qcpv_t13, &qcpv_t14, 4);
      HVX_Vector qcpv_t15;
      qcp_p_Q6_V_lo_W(&qcpv_t15, &vp4);
      qcp_p_Q6_V_vstu_variable(out + 32, 8, &qcpv_t15);
    }
    {
      const uint64_t vx5 = unaligned_load_u64(w5);
      HVX_VectorPair vp5;
      HVX_Vector qcpv_t16;
      qcp_p_Q6_V_vsplat_R(&qcpv_t16, (int) (uint32_t) (vx5 >> 32));
      HVX_Vector qcpv_t17;
      qcp_p_Q6_V_vsplat_R(&qcpv_t17, (int) (uint32_t) vx5);
      qcp_p_Q6_W_vshuff_VVR(&vp5, &qcpv_t16, &qcpv_t17, 4);
      HVX_Vector qcpv_t18;
      qcp_p_Q6_V_lo_W(&qcpv_t18, &vp5);
      qcp_p_Q6_V_vstu_variable(out + 40, 8, &qcpv_t18);
    }
    {
      const uint64_t vx6 = unaligned_load_u64(w6);
      HVX_VectorPair vp6;
      HVX_Vector qcpv_t19;
      qcp_p_Q6_V_vsplat_R(&qcpv_t19, (int) (uint32_t) (vx6 >> 32));
      HVX_Vector qcpv_t20;
      qcp_p_Q6_V_vsplat_R(&qcpv_t20, (int) (uint32_t) vx6);
      qcp_p_Q6_W_vshuff_VVR(&vp6, &qcpv_t19, &qcpv_t20, 4);
      HVX_Vector qcpv_t21;
      qcp_p_Q6_V_lo_W(&qcpv_t21, &vp6);
      qcp_p_Q6_V_vstu_variable(out + 48, 8, &qcpv_t21);
    }
    {
      const uint64_t vx7 = unaligned_load_u64(w7);
      HVX_VectorPair vp7;
      HVX_Vector qcpv_t22;
      qcp_p_Q6_V_vsplat_R(&qcpv_t22, (int) (uint32_t) (vx7 >> 32));
      HVX_Vector qcpv_t23;
      qcp_p_Q6_V_vsplat_R(&qcpv_t23, (int) (uint32_t) vx7);
      qcp_p_Q6_W_vshuff_VVR(&vp7, &qcpv_t22, &qcpv_t23, 4);
      HVX_Vector qcpv_t24;
      qcp_p_Q6_V_lo_W(&qcpv_t24, &vp7);
      qcp_p_Q6_V_vstu_variable(out + 56, 8, &qcpv_t24);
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
      HVX_VectorPair vp0;
      HVX_Vector qcpv_t25;
      qcp_p_Q6_V_vsplat_R(&qcpv_t25, (int) (uint32_t) (vx0 >> 32));
      HVX_Vector qcpv_t26;
      qcp_p_Q6_V_vsplat_R(&qcpv_t26, (int) (uint32_t) vx0);
      qcp_p_Q6_W_vshuff_VVR(&vp0, &qcpv_t25, &qcpv_t26, 4);
      HVX_Vector qcpv_t27;
      qcp_p_Q6_V_lo_W(&qcpv_t27, &vp0);
      qcp_p_Q6_V_vstu_variable(out + 0, 8, &qcpv_t27);
    }
    {
      const uint64_t vx1 = safe_load_u64(w1, k);
      HVX_VectorPair vp1;
      HVX_Vector qcpv_t28;
      qcp_p_Q6_V_vsplat_R(&qcpv_t28, (int) (uint32_t) (vx1 >> 32));
      HVX_Vector qcpv_t29;
      qcp_p_Q6_V_vsplat_R(&qcpv_t29, (int) (uint32_t) vx1);
      qcp_p_Q6_W_vshuff_VVR(&vp1, &qcpv_t28, &qcpv_t29, 4);
      HVX_Vector qcpv_t30;
      qcp_p_Q6_V_lo_W(&qcpv_t30, &vp1);
      qcp_p_Q6_V_vstu_variable(out + 8, 8, &qcpv_t30);
    }
    {
      const uint64_t vx2 = safe_load_u64(w2, k);
      HVX_VectorPair vp2;
      HVX_Vector qcpv_t31;
      qcp_p_Q6_V_vsplat_R(&qcpv_t31, (int) (uint32_t) (vx2 >> 32));
      HVX_Vector qcpv_t32;
      qcp_p_Q6_V_vsplat_R(&qcpv_t32, (int) (uint32_t) vx2);
      qcp_p_Q6_W_vshuff_VVR(&vp2, &qcpv_t31, &qcpv_t32, 4);
      HVX_Vector qcpv_t33;
      qcp_p_Q6_V_lo_W(&qcpv_t33, &vp2);
      qcp_p_Q6_V_vstu_variable(out + 16, 8, &qcpv_t33);
    }
    {
      const uint64_t vx3 = safe_load_u64(w3, k);
      HVX_VectorPair vp3;
      HVX_Vector qcpv_t34;
      qcp_p_Q6_V_vsplat_R(&qcpv_t34, (int) (uint32_t) (vx3 >> 32));
      HVX_Vector qcpv_t35;
      qcp_p_Q6_V_vsplat_R(&qcpv_t35, (int) (uint32_t) vx3);
      qcp_p_Q6_W_vshuff_VVR(&vp3, &qcpv_t34, &qcpv_t35, 4);
      HVX_Vector qcpv_t36;
      qcp_p_Q6_V_lo_W(&qcpv_t36, &vp3);
      qcp_p_Q6_V_vstu_variable(out + 24, 8, &qcpv_t36);
    }
    {
      const uint64_t vx4 = safe_load_u64(w4, k);
      HVX_VectorPair vp4;
      HVX_Vector qcpv_t37;
      qcp_p_Q6_V_vsplat_R(&qcpv_t37, (int) (uint32_t) (vx4 >> 32));
      HVX_Vector qcpv_t38;
      qcp_p_Q6_V_vsplat_R(&qcpv_t38, (int) (uint32_t) vx4);
      qcp_p_Q6_W_vshuff_VVR(&vp4, &qcpv_t37, &qcpv_t38, 4);
      HVX_Vector qcpv_t39;
      qcp_p_Q6_V_lo_W(&qcpv_t39, &vp4);
      qcp_p_Q6_V_vstu_variable(out + 32, 8, &qcpv_t39);
    }
    {
      const uint64_t vx5 = safe_load_u64(w5, k);
      HVX_VectorPair vp5;
      HVX_Vector qcpv_t40;
      qcp_p_Q6_V_vsplat_R(&qcpv_t40, (int) (uint32_t) (vx5 >> 32));
      HVX_Vector qcpv_t41;
      qcp_p_Q6_V_vsplat_R(&qcpv_t41, (int) (uint32_t) vx5);
      qcp_p_Q6_W_vshuff_VVR(&vp5, &qcpv_t40, &qcpv_t41, 4);
      HVX_Vector qcpv_t42;
      qcp_p_Q6_V_lo_W(&qcpv_t42, &vp5);
      qcp_p_Q6_V_vstu_variable(out + 40, 8, &qcpv_t42);
    }
    {
      const uint64_t vx6 = safe_load_u64(w6, k);
      HVX_VectorPair vp6;
      HVX_Vector qcpv_t43;
      qcp_p_Q6_V_vsplat_R(&qcpv_t43, (int) (uint32_t) (vx6 >> 32));
      HVX_Vector qcpv_t44;
      qcp_p_Q6_V_vsplat_R(&qcpv_t44, (int) (uint32_t) vx6);
      qcp_p_Q6_W_vshuff_VVR(&vp6, &qcpv_t43, &qcpv_t44, 4);
      HVX_Vector qcpv_t45;
      qcp_p_Q6_V_lo_W(&qcpv_t45, &vp6);
      qcp_p_Q6_V_vstu_variable(out + 48, 8, &qcpv_t45);
    }
    {
      const uint64_t vx7 = safe_load_u64(w7, k);
      HVX_VectorPair vp7;
      HVX_Vector qcpv_t46;
      qcp_p_Q6_V_vsplat_R(&qcpv_t46, (int) (uint32_t) (vx7 >> 32));
      HVX_Vector qcpv_t47;
      qcp_p_Q6_V_vsplat_R(&qcpv_t47, (int) (uint32_t) vx7);
      qcp_p_Q6_W_vshuff_VVR(&vp7, &qcpv_t46, &qcpv_t47, 4);
      HVX_Vector qcpv_t48;
      qcp_p_Q6_V_lo_W(&qcpv_t48, &vp7);
      qcp_p_Q6_V_vstu_variable(out + 56, 8, &qcpv_t48);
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
  HVX_Vector qcpv_t49;
  qcp_p_Q6_V_vsplat_R(&qcpv_t49, 0);
  qcp_p_Q6_V_vstu_variable(out, 32, &qcpv_t49);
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
    if (!(g != 0)) break;  /* R58: moved from the do-while condition */
  }
}
