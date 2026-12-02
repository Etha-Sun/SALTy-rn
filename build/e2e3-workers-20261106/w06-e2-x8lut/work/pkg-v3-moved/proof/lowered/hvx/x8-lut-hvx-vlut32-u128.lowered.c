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
#include "src/xnnpack/lut.h"


// Each vlut32 selects 32 table entries (index bits 4:0) out of one of eight
// 32-entry groups (index bits 7:5 must equal the immediate, otherwise the lane
// is zero), so eight vlut32/vlut32or cover the whole 256-entry table.
// The groups have to be interleaved inside the two table vectors as
//   vtable[g >> 2][64 * (g & 1) + ((g >> 1) & 1) + 2 * j] = table[32 * g + j],
// which is the byte interleave of the two 64-byte halves of each 128-byte half
// of the table (vror by 64, then vshuff with Rt = -1, low vector).
void xnn_x8_lut_ukernel__hvx_vlut32_u128(
    size_t batch,
    const uint8_t* input,
    uint8_t* output,
    const uint8_t* restrict table)
{
  assert(batch != 0);
  assert(batch % sizeof(uint8_t) == 0);
  assert(input != NULL);
  assert(output != NULL);

  HVX_Vector vt_lo;
  qcp_p_load_HVX_UVector_uint8_t(&vt_lo, table);
  HVX_Vector vt_hi;
  qcp_p_load_HVX_UVector_uint8_t(&vt_hi, (table + 128));
  HVX_Vector vtable0;
  HVX_VectorPair qcpv_t1;
  HVX_Vector qcpv_t2;
  qcp_p_Q6_V_vror_VR(&qcpv_t2, &vt_lo, 64);
  qcp_p_Q6_W_vshuff_VVR(&qcpv_t1, &qcpv_t2, &vt_lo, -1);
  qcp_p_Q6_V_lo_W(&vtable0, &qcpv_t1);
  HVX_Vector vtable1;
  HVX_VectorPair qcpv_t3;
  HVX_Vector qcpv_t4;
  qcp_p_Q6_V_vror_VR(&qcpv_t4, &vt_hi, 64);
  qcp_p_Q6_W_vshuff_VVR(&qcpv_t3, &qcpv_t4, &vt_hi, -1);
  qcp_p_Q6_V_lo_W(&vtable1, &qcpv_t3);

  for (; batch >= 128 * sizeof(uint8_t); batch -= 128 * sizeof(uint8_t)) {
    HVX_Vector vx;
    qcp_p_load_HVX_UVector_uint8_t(&vx, input);
    input += 128;

    HVX_Vector vy;
    qcp_p_Q6_Vb_vlut32_VbVbR(&vy, &vx, &vtable0, 0);
    HVX_Vector qcpv_t5;
    qcp_p_Q6_Vb_vlut32or_VbVbVbR(&qcpv_t5, &vy, &vx, &vtable0, 1);
    qcp_p_copy_HVX_Vector(&vy, &qcpv_t5);
    HVX_Vector qcpv_t6;
    qcp_p_Q6_Vb_vlut32or_VbVbVbR(&qcpv_t6, &vy, &vx, &vtable0, 2);
    qcp_p_copy_HVX_Vector(&vy, &qcpv_t6);
    HVX_Vector qcpv_t7;
    qcp_p_Q6_Vb_vlut32or_VbVbVbR(&qcpv_t7, &vy, &vx, &vtable0, 3);
    qcp_p_copy_HVX_Vector(&vy, &qcpv_t7);
    HVX_Vector qcpv_t8;
    qcp_p_Q6_Vb_vlut32or_VbVbVbR(&qcpv_t8, &vy, &vx, &vtable1, 4);
    qcp_p_copy_HVX_Vector(&vy, &qcpv_t8);
    HVX_Vector qcpv_t9;
    qcp_p_Q6_Vb_vlut32or_VbVbVbR(&qcpv_t9, &vy, &vx, &vtable1, 5);
    qcp_p_copy_HVX_Vector(&vy, &qcpv_t9);
    HVX_Vector qcpv_t10;
    qcp_p_Q6_Vb_vlut32or_VbVbVbR(&qcpv_t10, &vy, &vx, &vtable1, 6);
    qcp_p_copy_HVX_Vector(&vy, &qcpv_t10);
    HVX_Vector qcpv_t11;
    qcp_p_Q6_Vb_vlut32or_VbVbVbR(&qcpv_t11, &vy, &vx, &vtable1, 7);
    qcp_p_copy_HVX_Vector(&vy, &qcpv_t11);

    qcp_p_store_HVX_UVector_uint8_t(output, &vy);
    output += 128;
  }
  if XNN_UNLIKELY(batch != 0) {
    HVX_Vector vx;
    qcp_p_load_HVX_UVector_uint8_t(&vx, input);

    HVX_Vector vy;
    qcp_p_Q6_Vb_vlut32_VbVbR(&vy, &vx, &vtable0, 0);
    HVX_Vector qcpv_t12;
    qcp_p_Q6_Vb_vlut32or_VbVbVbR(&qcpv_t12, &vy, &vx, &vtable0, 1);
    qcp_p_copy_HVX_Vector(&vy, &qcpv_t12);
    HVX_Vector qcpv_t13;
    qcp_p_Q6_Vb_vlut32or_VbVbVbR(&qcpv_t13, &vy, &vx, &vtable0, 2);
    qcp_p_copy_HVX_Vector(&vy, &qcpv_t13);
    HVX_Vector qcpv_t14;
    qcp_p_Q6_Vb_vlut32or_VbVbVbR(&qcpv_t14, &vy, &vx, &vtable0, 3);
    qcp_p_copy_HVX_Vector(&vy, &qcpv_t14);
    HVX_Vector qcpv_t15;
    qcp_p_Q6_Vb_vlut32or_VbVbVbR(&qcpv_t15, &vy, &vx, &vtable1, 4);
    qcp_p_copy_HVX_Vector(&vy, &qcpv_t15);
    HVX_Vector qcpv_t16;
    qcp_p_Q6_Vb_vlut32or_VbVbVbR(&qcpv_t16, &vy, &vx, &vtable1, 5);
    qcp_p_copy_HVX_Vector(&vy, &qcpv_t16);
    HVX_Vector qcpv_t17;
    qcp_p_Q6_Vb_vlut32or_VbVbVbR(&qcpv_t17, &vy, &vx, &vtable1, 6);
    qcp_p_copy_HVX_Vector(&vy, &qcpv_t17);
    HVX_Vector qcpv_t18;
    qcp_p_Q6_Vb_vlut32or_VbVbVbR(&qcpv_t18, &vy, &vx, &vtable1, 7);
    qcp_p_copy_HVX_Vector(&vy, &qcpv_t18);

    uint8_t vtail[128] __attribute__((aligned(128)));
    qcp_p_store_HVX_Vector_uint8_t(vtail, &vy);
    const uint8_t* vsrc = vtail;
    do {
      *output = *vsrc; output += 1; vsrc += 1;
      batch -= sizeof(uint8_t);
    } while (batch != 0);
  }
}
