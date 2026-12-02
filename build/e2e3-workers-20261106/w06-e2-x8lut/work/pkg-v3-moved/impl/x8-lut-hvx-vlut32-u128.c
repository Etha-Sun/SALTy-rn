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

  const HVX_Vector vt_lo = *((const HVX_UVector*) table);
  const HVX_Vector vt_hi = *((const HVX_UVector*) (table + 128));
  const HVX_Vector vtable0 = Q6_V_lo_W(Q6_W_vshuff_VVR(Q6_V_vror_VR(vt_lo, 64), vt_lo, -1));
  const HVX_Vector vtable1 = Q6_V_lo_W(Q6_W_vshuff_VVR(Q6_V_vror_VR(vt_hi, 64), vt_hi, -1));

  for (; batch >= 128 * sizeof(uint8_t); batch -= 128 * sizeof(uint8_t)) {
    const HVX_Vector vx = *((const HVX_UVector*) input);
    input += 128;

    HVX_Vector vy = Q6_Vb_vlut32_VbVbR(vx, vtable0, 0);
    vy = Q6_Vb_vlut32or_VbVbVbR(vy, vx, vtable0, 1);
    vy = Q6_Vb_vlut32or_VbVbVbR(vy, vx, vtable0, 2);
    vy = Q6_Vb_vlut32or_VbVbVbR(vy, vx, vtable0, 3);
    vy = Q6_Vb_vlut32or_VbVbVbR(vy, vx, vtable1, 4);
    vy = Q6_Vb_vlut32or_VbVbVbR(vy, vx, vtable1, 5);
    vy = Q6_Vb_vlut32or_VbVbVbR(vy, vx, vtable1, 6);
    vy = Q6_Vb_vlut32or_VbVbVbR(vy, vx, vtable1, 7);

    *((HVX_UVector*) output) = vy;
    output += 128;
  }
  if XNN_UNLIKELY(batch != 0) {
    const HVX_Vector vx = *((const HVX_UVector*) input);

    HVX_Vector vy = Q6_Vb_vlut32_VbVbR(vx, vtable0, 0);
    vy = Q6_Vb_vlut32or_VbVbVbR(vy, vx, vtable0, 1);
    vy = Q6_Vb_vlut32or_VbVbVbR(vy, vx, vtable0, 2);
    vy = Q6_Vb_vlut32or_VbVbVbR(vy, vx, vtable0, 3);
    vy = Q6_Vb_vlut32or_VbVbVbR(vy, vx, vtable1, 4);
    vy = Q6_Vb_vlut32or_VbVbVbR(vy, vx, vtable1, 5);
    vy = Q6_Vb_vlut32or_VbVbVbR(vy, vx, vtable1, 6);
    vy = Q6_Vb_vlut32or_VbVbVbR(vy, vx, vtable1, 7);

    uint8_t vtail[128] __attribute__((aligned(128)));
    *((HVX_Vector*) vtail) = vy;
    const uint8_t* vsrc = vtail;
    do {
      *output++ = *vsrc++;
      batch -= sizeof(uint8_t);
    } while (batch != 0);
  }
}
