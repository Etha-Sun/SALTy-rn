#include "qcp_rvv_ptr_ops.h"  /* inserted by rvv_ptr_lower */
// Copyright 2026 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.

#include <riscv_vector.h>

#include <assert.h>

#include "src/xnnpack/common.h"
#include "src/xnnpack/math.h"
#include "src/xnnpack/transpose.h"

// Vector-length agnostic transpose: the block height is strip-mined with vsetvl,
// up to 4 columns are handled per pass by one strided segment load (the load
// itself performs the transpose) followed by unit-stride stores of the columns.
void xnn_x64_transposec_ukernel__vlx4_rvv(
  const uint64_t* input,
  uint64_t* output,
  size_t input_stride,
  size_t output_stride,
  size_t block_width,
  size_t block_height) XNN_OOB_READS
{
  assert(block_width == 1 || output_stride >= block_height * sizeof(uint64_t));
  assert(block_height == 1 || input_stride >= block_width * sizeof(uint64_t));

  const size_t tile_width = 4;
  const size_t tile_wbytes = tile_width * sizeof(uint64_t);

  do {
    const uint64_t* i0 = input;
    uint64_t* o0 = output;
    uint64_t* o1 = (uint64_t*) ((uintptr_t) o0 + output_stride);
    uint64_t* o2 = (uint64_t*) ((uintptr_t) o1 + output_stride);
    uint64_t* o3 = (uint64_t*) ((uintptr_t) o2 + output_stride);
    size_t bh = block_height;
    while (bh != 0) {
      const size_t vl = __riscv_vsetvl_e64m1(bh);
      switch (min(block_width, tile_width)) {
        case 4: {
          vuint64m1x4_t tuple;
          qcp_p_vlsseg4e64_v_u64m1x4(&tuple, i0, input_stride, vl);
          vuint64m1_t qcpv_t1;
          qcp_p_vget_v_u64m1x4_u64m1(&qcpv_t1, &tuple, 0);
          qcp_p_vse64_v_u64m1(o0, &qcpv_t1, vl);
          vuint64m1_t qcpv_t2;
          qcp_p_vget_v_u64m1x4_u64m1(&qcpv_t2, &tuple, 1);
          qcp_p_vse64_v_u64m1(o1, &qcpv_t2, vl);
          vuint64m1_t qcpv_t3;
          qcp_p_vget_v_u64m1x4_u64m1(&qcpv_t3, &tuple, 2);
          qcp_p_vse64_v_u64m1(o2, &qcpv_t3, vl);
          vuint64m1_t qcpv_t4;
          qcp_p_vget_v_u64m1x4_u64m1(&qcpv_t4, &tuple, 3);
          qcp_p_vse64_v_u64m1(o3, &qcpv_t4, vl);
          break;
        }
        case 3: {
          vuint64m1x3_t tuple;
          qcp_p_vlsseg3e64_v_u64m1x3(&tuple, i0, input_stride, vl);
          vuint64m1_t qcpv_t5;
          qcp_p_vget_v_u64m1x3_u64m1(&qcpv_t5, &tuple, 0);
          qcp_p_vse64_v_u64m1(o0, &qcpv_t5, vl);
          vuint64m1_t qcpv_t6;
          qcp_p_vget_v_u64m1x3_u64m1(&qcpv_t6, &tuple, 1);
          qcp_p_vse64_v_u64m1(o1, &qcpv_t6, vl);
          vuint64m1_t qcpv_t7;
          qcp_p_vget_v_u64m1x3_u64m1(&qcpv_t7, &tuple, 2);
          qcp_p_vse64_v_u64m1(o2, &qcpv_t7, vl);
          break;
        }
        case 2: {
          vuint64m1x2_t tuple;
          qcp_p_vlsseg2e64_v_u64m1x2(&tuple, i0, input_stride, vl);
          vuint64m1_t qcpv_t8;
          qcp_p_vget_v_u64m1x2_u64m1(&qcpv_t8, &tuple, 0);
          qcp_p_vse64_v_u64m1(o0, &qcpv_t8, vl);
          vuint64m1_t qcpv_t9;
          qcp_p_vget_v_u64m1x2_u64m1(&qcpv_t9, &tuple, 1);
          qcp_p_vse64_v_u64m1(o1, &qcpv_t9, vl);
          break;
        }
        case 1: {
          vuint64m1_t v_d0;
          qcp_p_vlse64_v_u64m1(&v_d0, i0, input_stride, vl);
          qcp_p_vse64_v_u64m1(o0, &v_d0, vl);
          break;
        }
        default:
          XNN_UNREACHABLE;
      }
      i0 = (const uint64_t*) ((uintptr_t) i0 + vl * input_stride);
      o0 += vl;
      o1 += vl;
      o2 += vl;
      o3 += vl;
      bh -= vl;
    }
    input = (const uint64_t*) ((uintptr_t) input + tile_wbytes);
    output = (uint64_t*) ((uintptr_t) output + tile_width * output_stride);
    block_width = doz(block_width, tile_width);
  } while (block_width != 0);
}
