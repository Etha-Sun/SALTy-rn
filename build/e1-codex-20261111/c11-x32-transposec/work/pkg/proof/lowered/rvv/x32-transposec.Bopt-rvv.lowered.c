#include "qcp_rvv_ptr_ops.h"  /* inserted by rvv_ptr_lower */
void xnn_x32_transposec_ukernel__8xv2_rvv(
    const uint32_t* input,
    uint32_t* output,
    size_t input_stride,
    size_t output_stride,
    size_t block_width,
    size_t block_height)
{
  assert(block_width == 1 || output_stride >= block_height * sizeof(uint32_t));
  assert(block_height == 1 || input_stride >= block_width * sizeof(uint32_t));

  const size_t input_stride_u32 = input_stride / sizeof(uint32_t);
  const size_t output_stride_u32 = output_stride / sizeof(uint32_t);

  for (size_t bh = 0; bh < block_height; ) {
    const size_t vl = __riscv_vsetvl_e32m2(block_height - bh);

    const uint32_t* i_row = input + bh * input_stride_u32;
    uint32_t* o_col = output + bh;

    size_t bw = 0;
    for (; bw + 8 <= block_width; bw += 8) {
      const uint32_t* i_ptr = i_row + bw;
      uint32_t* o_ptr = o_col + bw * output_stride_u32;

      // Issue loads with the first half of each tuple's stores interleaved to
      // cover segmented-load latency.
      vuint32m2x4_t tuple0;
      qcp_p_vlsseg4e32_v_u32m2x4(&tuple0, i_ptr + 0, input_stride, vl);
      vuint32m2_t qcpv_t1;
      qcp_p_vget_v_u32m2x4_u32m2(&qcpv_t1, &tuple0, 0);
      qcp_p_vse32_v_u32m2(o_ptr + 0 * output_stride_u32, &qcpv_t1, vl);
      vuint32m2_t qcpv_t2;
      qcp_p_vget_v_u32m2x4_u32m2(&qcpv_t2, &tuple0, 1);
      qcp_p_vse32_v_u32m2(o_ptr + 1 * output_stride_u32, &qcpv_t2, vl);
      vuint32m2x4_t tuple1;
      qcp_p_vlsseg4e32_v_u32m2x4(&tuple1, i_ptr + 4, input_stride, vl);

      // Drain remaining stores.
      vuint32m2_t qcpv_t3;
      qcp_p_vget_v_u32m2x4_u32m2(&qcpv_t3, &tuple0, 2);
      qcp_p_vse32_v_u32m2(o_ptr + 2 * output_stride_u32, &qcpv_t3, vl);
      vuint32m2_t qcpv_t4;
      qcp_p_vget_v_u32m2x4_u32m2(&qcpv_t4, &tuple0, 3);
      qcp_p_vse32_v_u32m2(o_ptr + 3 * output_stride_u32, &qcpv_t4, vl);
      vuint32m2_t qcpv_t5;
      qcp_p_vget_v_u32m2x4_u32m2(&qcpv_t5, &tuple1, 0);
      qcp_p_vse32_v_u32m2(o_ptr + 4 * output_stride_u32, &qcpv_t5, vl);
      vuint32m2_t qcpv_t6;
      qcp_p_vget_v_u32m2x4_u32m2(&qcpv_t6, &tuple1, 1);
      qcp_p_vse32_v_u32m2(o_ptr + 5 * output_stride_u32, &qcpv_t6, vl);
      vuint32m2_t qcpv_t7;
      qcp_p_vget_v_u32m2x4_u32m2(&qcpv_t7, &tuple1, 2);
      qcp_p_vse32_v_u32m2(o_ptr + 6 * output_stride_u32, &qcpv_t7, vl);
      vuint32m2_t qcpv_t8;
      qcp_p_vget_v_u32m2x4_u32m2(&qcpv_t8, &tuple1, 3);
      qcp_p_vse32_v_u32m2(o_ptr + 7 * output_stride_u32, &qcpv_t8, vl);
    }

    // Column tail: 0 < (block_width - bw) < TILE_WIDTH.
    // Keep LMUL=2 so the same vl rows are processed, splitting the tail
    // into legal vlsseg calls where needed (EMUL * NFIELDS <= 8).
    if (bw < block_width) {
      const size_t bw_tail = block_width - bw;
      const uint32_t* i_ptr = i_row + bw;
      uint32_t* o_ptr = o_col + bw * output_stride_u32;
      switch (bw_tail) {
        case 7: {
          vuint32m2x4_t tuple0;
          qcp_p_vlsseg4e32_v_u32m2x4(&tuple0, i_ptr + 0, input_stride, vl);
          vuint32m2x3_t tuple1;
          qcp_p_vlsseg3e32_v_u32m2x3(&tuple1, i_ptr + 4, input_stride, vl);
          vuint32m2_t qcpv_t9;
          qcp_p_vget_v_u32m2x4_u32m2(&qcpv_t9, &tuple0, 0);
          qcp_p_vse32_v_u32m2(o_ptr + 0 * output_stride_u32, &qcpv_t9, vl);
          vuint32m2_t qcpv_t10;
          qcp_p_vget_v_u32m2x4_u32m2(&qcpv_t10, &tuple0, 1);
          qcp_p_vse32_v_u32m2(o_ptr + 1 * output_stride_u32, &qcpv_t10, vl);
          vuint32m2_t qcpv_t11;
          qcp_p_vget_v_u32m2x4_u32m2(&qcpv_t11, &tuple0, 2);
          qcp_p_vse32_v_u32m2(o_ptr + 2 * output_stride_u32, &qcpv_t11, vl);
          vuint32m2_t qcpv_t12;
          qcp_p_vget_v_u32m2x4_u32m2(&qcpv_t12, &tuple0, 3);
          qcp_p_vse32_v_u32m2(o_ptr + 3 * output_stride_u32, &qcpv_t12, vl);
          vuint32m2_t qcpv_t13;
          qcp_p_vget_v_u32m2x3_u32m2(&qcpv_t13, &tuple1, 0);
          qcp_p_vse32_v_u32m2(o_ptr + 4 * output_stride_u32, &qcpv_t13, vl);
          vuint32m2_t qcpv_t14;
          qcp_p_vget_v_u32m2x3_u32m2(&qcpv_t14, &tuple1, 1);
          qcp_p_vse32_v_u32m2(o_ptr + 5 * output_stride_u32, &qcpv_t14, vl);
          vuint32m2_t qcpv_t15;
          qcp_p_vget_v_u32m2x3_u32m2(&qcpv_t15, &tuple1, 2);
          qcp_p_vse32_v_u32m2(o_ptr + 6 * output_stride_u32, &qcpv_t15, vl);
          break;
        }
        case 6: {
          vuint32m2x4_t tuple0;
          qcp_p_vlsseg4e32_v_u32m2x4(&tuple0, i_ptr + 0, input_stride, vl);
          vuint32m2x2_t tuple1;
          qcp_p_vlsseg2e32_v_u32m2x2(&tuple1, i_ptr + 4, input_stride, vl);
          vuint32m2_t qcpv_t16;
          qcp_p_vget_v_u32m2x4_u32m2(&qcpv_t16, &tuple0, 0);
          qcp_p_vse32_v_u32m2(o_ptr + 0 * output_stride_u32, &qcpv_t16, vl);
          vuint32m2_t qcpv_t17;
          qcp_p_vget_v_u32m2x4_u32m2(&qcpv_t17, &tuple0, 1);
          qcp_p_vse32_v_u32m2(o_ptr + 1 * output_stride_u32, &qcpv_t17, vl);
          vuint32m2_t qcpv_t18;
          qcp_p_vget_v_u32m2x4_u32m2(&qcpv_t18, &tuple0, 2);
          qcp_p_vse32_v_u32m2(o_ptr + 2 * output_stride_u32, &qcpv_t18, vl);
          vuint32m2_t qcpv_t19;
          qcp_p_vget_v_u32m2x4_u32m2(&qcpv_t19, &tuple0, 3);
          qcp_p_vse32_v_u32m2(o_ptr + 3 * output_stride_u32, &qcpv_t19, vl);
          vuint32m2_t qcpv_t20;
          qcp_p_vget_v_u32m2x2_u32m2(&qcpv_t20, &tuple1, 0);
          qcp_p_vse32_v_u32m2(o_ptr + 4 * output_stride_u32, &qcpv_t20, vl);
          vuint32m2_t qcpv_t21;
          qcp_p_vget_v_u32m2x2_u32m2(&qcpv_t21, &tuple1, 1);
          qcp_p_vse32_v_u32m2(o_ptr + 5 * output_stride_u32, &qcpv_t21, vl);
          break;
        }
        case 5: {
          vuint32m2x4_t tuple0;
          qcp_p_vlsseg4e32_v_u32m2x4(&tuple0, i_ptr + 0, input_stride, vl);
          vuint32m2_t tuple1;
          qcp_p_vlse32_v_u32m2(&tuple1, i_ptr + 4, input_stride, vl);
          vuint32m2_t qcpv_t22;
          qcp_p_vget_v_u32m2x4_u32m2(&qcpv_t22, &tuple0, 0);
          qcp_p_vse32_v_u32m2(o_ptr + 0 * output_stride_u32, &qcpv_t22, vl);
          vuint32m2_t qcpv_t23;
          qcp_p_vget_v_u32m2x4_u32m2(&qcpv_t23, &tuple0, 1);
          qcp_p_vse32_v_u32m2(o_ptr + 1 * output_stride_u32, &qcpv_t23, vl);
          vuint32m2_t qcpv_t24;
          qcp_p_vget_v_u32m2x4_u32m2(&qcpv_t24, &tuple0, 2);
          qcp_p_vse32_v_u32m2(o_ptr + 2 * output_stride_u32, &qcpv_t24, vl);
          vuint32m2_t qcpv_t25;
          qcp_p_vget_v_u32m2x4_u32m2(&qcpv_t25, &tuple0, 3);
          qcp_p_vse32_v_u32m2(o_ptr + 3 * output_stride_u32, &qcpv_t25, vl);
          qcp_p_vse32_v_u32m2(o_ptr + 4 * output_stride_u32, &tuple1, vl);
          break;
        }
        case 4: {
          vuint32m2x4_t tuple0;
          qcp_p_vlsseg4e32_v_u32m2x4(&tuple0, i_ptr + 0, input_stride, vl);
          vuint32m2_t qcpv_t26;
          qcp_p_vget_v_u32m2x4_u32m2(&qcpv_t26, &tuple0, 0);
          qcp_p_vse32_v_u32m2(o_ptr + 0 * output_stride_u32, &qcpv_t26, vl);
          vuint32m2_t qcpv_t27;
          qcp_p_vget_v_u32m2x4_u32m2(&qcpv_t27, &tuple0, 1);
          qcp_p_vse32_v_u32m2(o_ptr + 1 * output_stride_u32, &qcpv_t27, vl);
          vuint32m2_t qcpv_t28;
          qcp_p_vget_v_u32m2x4_u32m2(&qcpv_t28, &tuple0, 2);
          qcp_p_vse32_v_u32m2(o_ptr + 2 * output_stride_u32, &qcpv_t28, vl);
          vuint32m2_t qcpv_t29;
          qcp_p_vget_v_u32m2x4_u32m2(&qcpv_t29, &tuple0, 3);
          qcp_p_vse32_v_u32m2(o_ptr + 3 * output_stride_u32, &qcpv_t29, vl);
          break;
        }
        case 3: {
          vuint32m2x3_t tuple0;
          qcp_p_vlsseg3e32_v_u32m2x3(&tuple0, i_ptr + 0, input_stride, vl);
          vuint32m2_t qcpv_t30;
          qcp_p_vget_v_u32m2x3_u32m2(&qcpv_t30, &tuple0, 0);
          qcp_p_vse32_v_u32m2(o_ptr + 0 * output_stride_u32, &qcpv_t30, vl);
          vuint32m2_t qcpv_t31;
          qcp_p_vget_v_u32m2x3_u32m2(&qcpv_t31, &tuple0, 1);
          qcp_p_vse32_v_u32m2(o_ptr + 1 * output_stride_u32, &qcpv_t31, vl);
          vuint32m2_t qcpv_t32;
          qcp_p_vget_v_u32m2x3_u32m2(&qcpv_t32, &tuple0, 2);
          qcp_p_vse32_v_u32m2(o_ptr + 2 * output_stride_u32, &qcpv_t32, vl);
          break;
        }
        case 2: {
          vuint32m2x2_t tuple0;
          qcp_p_vlsseg2e32_v_u32m2x2(&tuple0, i_ptr + 0, input_stride, vl);
          vuint32m2_t qcpv_t33;
          qcp_p_vget_v_u32m2x2_u32m2(&qcpv_t33, &tuple0, 0);
          qcp_p_vse32_v_u32m2(o_ptr + 0 * output_stride_u32, &qcpv_t33, vl);
          vuint32m2_t qcpv_t34;
          qcp_p_vget_v_u32m2x2_u32m2(&qcpv_t34, &tuple0, 1);
          qcp_p_vse32_v_u32m2(o_ptr + 1 * output_stride_u32, &qcpv_t34, vl);
          break;
        }
        case 1: {
          vuint32m2_t v;
          qcp_p_vlse32_v_u32m2(&v, i_ptr, input_stride, vl);
          qcp_p_vse32_v_u32m2(o_ptr, &v, vl);
          break;
        }
        default:
          XNN_UNREACHABLE;
      }
    }

    bh += vl;
  }
}
