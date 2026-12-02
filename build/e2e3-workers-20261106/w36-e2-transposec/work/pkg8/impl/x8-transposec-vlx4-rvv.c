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
void xnn_x8_transposec_ukernel__vlx4_rvv(
  const uint8_t* input,
  uint8_t* output,
  size_t input_stride,
  size_t output_stride,
  size_t block_width,
  size_t block_height) XNN_OOB_READS
{
  assert(block_width == 1 || output_stride >= block_height * sizeof(uint8_t));
  assert(block_height == 1 || input_stride >= block_width * sizeof(uint8_t));

  const size_t tile_width = 4;
  const size_t tile_wbytes = tile_width * sizeof(uint8_t);

  do {
    const uint8_t* i0 = input;
    uint8_t* o0 = output;
    uint8_t* o1 = (uint8_t*) ((uintptr_t) o0 + output_stride);
    uint8_t* o2 = (uint8_t*) ((uintptr_t) o1 + output_stride);
    uint8_t* o3 = (uint8_t*) ((uintptr_t) o2 + output_stride);
    size_t bh = block_height;
    while (bh != 0) {
      const size_t vl = __riscv_vsetvl_e8m1(bh);
      switch (min(block_width, tile_width)) {
        case 4: {
          vuint8m1x4_t tuple = __riscv_vlsseg4e8_v_u8m1x4(i0, input_stride, vl);
          __riscv_vse8_v_u8m1(o0, __riscv_vget_v_u8m1x4_u8m1(tuple, 0), vl);
          __riscv_vse8_v_u8m1(o1, __riscv_vget_v_u8m1x4_u8m1(tuple, 1), vl);
          __riscv_vse8_v_u8m1(o2, __riscv_vget_v_u8m1x4_u8m1(tuple, 2), vl);
          __riscv_vse8_v_u8m1(o3, __riscv_vget_v_u8m1x4_u8m1(tuple, 3), vl);
          break;
        }
        case 3: {
          vuint8m1x3_t tuple = __riscv_vlsseg3e8_v_u8m1x3(i0, input_stride, vl);
          __riscv_vse8_v_u8m1(o0, __riscv_vget_v_u8m1x3_u8m1(tuple, 0), vl);
          __riscv_vse8_v_u8m1(o1, __riscv_vget_v_u8m1x3_u8m1(tuple, 1), vl);
          __riscv_vse8_v_u8m1(o2, __riscv_vget_v_u8m1x3_u8m1(tuple, 2), vl);
          break;
        }
        case 2: {
          vuint8m1x2_t tuple = __riscv_vlsseg2e8_v_u8m1x2(i0, input_stride, vl);
          __riscv_vse8_v_u8m1(o0, __riscv_vget_v_u8m1x2_u8m1(tuple, 0), vl);
          __riscv_vse8_v_u8m1(o1, __riscv_vget_v_u8m1x2_u8m1(tuple, 1), vl);
          break;
        }
        case 1: {
          vuint8m1_t v_d0 = __riscv_vlse8_v_u8m1(i0, input_stride, vl);
          __riscv_vse8_v_u8m1(o0, v_d0, vl);
          break;
        }
        default:
          XNN_UNREACHABLE;
      }
      i0 = (const uint8_t*) ((uintptr_t) i0 + vl * input_stride);
      o0 += vl;
      o1 += vl;
      o2 += vl;
      o3 += vl;
      bh -= vl;
    }
    input = (const uint8_t*) ((uintptr_t) input + tile_wbytes);
    output = (uint8_t*) ((uintptr_t) output + tile_width * output_stride);
    block_width = doz(block_width, tile_width);
  } while (block_width != 0);
}
