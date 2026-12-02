// Copyright 2020 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.

#include <assert.h>

#include <emmintrin.h>

#include "src/xnnpack/unpool.h"


void xnn_x32_unpool_ukernel__sse2(
    size_t kernel_elements,
    size_t channels,
    uint32_t fill,
    const uint32_t* input,
    const uint32_t* index,
    uint32_t** output)
{
  // Pre-initialize outputs with constant.
  __m128i vfill;
  qcpo__mm_set1_epi32(&vfill, (int) fill);
  uint32_t** os = output;
  while (1) {
    uint32_t* o = *os; os += 1;
    size_t c = channels;
    for (; c >= 4; c -= 4) {
      qcpo__mm_storeu_si128((__m128i*) o, &vfill);
      o += 4;
    }
    if (c != 0) {
      if (c & 2) {
        qcpo__mm_storel_epi64((__m128i*) o, &vfill);
        o += 2;
      }
      if (c & 1) {
        *((int*) o) = qcpo__mm_cvtsi128_si32(&vfill);
      }
    }
    kernel_elements -= 1;  /* R15: moved from the do-while condition */
    if (!(kernel_elements != 0)) break;  /* R58: moved from the do-while condition */
  }

  // Copy indexed elements to output.
  size_t offset = 0;
  while (1) {
    const uint32_t i = *index; index += 1;
    *((uint32_t*) ((uintptr_t) output[i] + offset)) = *input; input += 1;
    offset += sizeof(uint32_t);
    channels -= 1;  /* R15: moved from the do-while condition */
    if (!(channels != 0)) break;  /* R58: moved from the do-while condition */
  }
}
