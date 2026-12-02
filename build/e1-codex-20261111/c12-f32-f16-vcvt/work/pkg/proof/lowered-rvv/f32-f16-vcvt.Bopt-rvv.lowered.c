#include "qcp_rvv_ptr_ops.h"  /* inserted by rvv_ptr_lower */
#include <riscv_vector.h>
#include <assert.h>
#include <stdint.h>
#include <stddef.h>

void test_rvv(
    size_t batch,
    const float* input,
    uint16_t* output,
    const void* params)
{
  assert(batch != 0);
  assert(batch % sizeof(float) == 0);
  assert(input != NULL);
  assert(output != NULL);

  size_t n = batch / sizeof(float);
  if (n == 0) return;

  size_t i = 0;

  // Initial Load: Start the pipeline by fetching the first buffer
  size_t vl = __riscv_vsetvl_e32m8(n);
  vfloat32m8_t vx;
  qcp_p_vle32_v_f32m8(&vx, input, vl);
  i += vl;

  while (i < n) {
    // Compute: Convert current vx (LMUL=8) to 16-bit packed format (LMUL=4)
    vuint32m8_t vx_u;
    qcp_p_vreinterpret_v_f32m8_u32m8(&vx_u, &vx);
    vuint16m4_t vsignh;
    qcp_p_vnsrl_wx_u16m4(&vsignh, &vx_u, 16, vl);

    vfloat32m8_t vabsx;
    qcp_p_vfabs_v_f32m8(&vabsx, &vx, vl);
    vuint32m8_t vabsx_u;
    qcp_p_vreinterpret_v_f32m8_u32m8(&vabsx_u, &vabsx);

    vuint32m8_t vbias;
    qcp_p_vadd_vx_u32m8(&vbias, &vabsx_u, UINT32_C(0x07800000), vl);
    vfloat32m8_t vf;
    qcp_p_vfmul_vf_f32m8(&vf, &vabsx, 5192296858534827628530496329220096.0f, vl);
    
    // Double Buffering: Load next data while computing current.
    // Placed here (after vabsx has been consumed and vx is dead) to keep peak 
    // vector register pressure <= 28, completely avoiding register spilling 
    // while effectively interleaving VLS and VXS instructions to balance Saturn's shallow queues.
    size_t next_vl = __riscv_vsetvl_e32m8(n - i);
    vfloat32m8_t next_vx;
    qcp_p_vle32_v_f32m8(&next_vx, input + i, next_vl);
    
    vuint32m8_t qcpv_t1;
    qcp_p_vand_vx_u32m8(&qcpv_t1, &vbias, UINT32_C(0x7F800000), vl);
    qcp_p_copy_vuint32m8_t(&vbias, &qcpv_t1);
    vuint32m8_t qcpv_t2;
    qcp_p_vmaxu_vx_u32m8(&qcpv_t2, &vbias, UINT32_C(0x40000000), vl);
    qcp_p_copy_vuint32m8_t(&vbias, &qcpv_t2);
    
    vfloat32m8_t vbias_f;
    qcp_p_vreinterpret_v_u32m8_f32m8(&vbias_f, &vbias);
    vfloat32m8_t qcpv_t3;
    qcp_p_vfmadd_vf_f32m8(&qcpv_t3, &vf, 7.7037197775489434122239117703397092741524065928615527809597551822662353515625e-34f, &vbias_f, vl);
    qcp_p_copy_vfloat32m8_t(&vf, &qcpv_t3);
    vuint32m8_t vf_u;
    qcp_p_vreinterpret_v_f32m8_u32m8(&vf_u, &vf);

    vuint16m4_t vexph;
    qcp_p_vnsrl_wx_u16m4(&vexph, &vf_u, 13, vl);
    vuint16m4_t vmanth;
    qcp_p_vnsrl_wx_u16m4(&vmanth, &vf_u, 0, vl);
    
    vuint16m4_t qcpv_t4;
    qcp_p_vand_vx_u16m4(&qcpv_t4, &vexph, UINT16_C(0x7C00), vl);
    qcp_p_copy_vuint16m4_t(&vexph, &qcpv_t4);
    vuint16m4_t qcpv_t5;
    qcp_p_vand_vx_u16m4(&qcpv_t5, &vmanth, UINT16_C(0x0FFF), vl);
    qcp_p_copy_vuint16m4_t(&vmanth, &qcpv_t5);
    vuint16m4_t qcpv_t6;
    qcp_p_vand_vx_u16m4(&qcpv_t6, &vsignh, UINT16_C(0x8000), vl);
    qcp_p_copy_vuint16m4_t(&vsignh, &qcpv_t6);

    vuint16m4_t vh;
    qcp_p_vadd_vv_u16m4(&vh, &vmanth, &vexph, vl);
    vuint16m4_t qcpv_t7;
    qcp_p_vor_vv_u16m4(&qcpv_t7, &vh, &vsignh, vl);
    qcp_p_copy_vuint16m4_t(&vh, &qcpv_t7);

    // Store the results of the current iteration. 
    // Offset calculation cleanly aligns with the pointer progression.
    qcp_p_vse16_v_u16m4(output + i - vl, &vh, vl);

    // Rotate buffers for the next iteration
    qcp_p_copy_vfloat32m8_t(&vx, &next_vx);
    vl = next_vl;
    i += next_vl;
  }

  // Final Drain: Process the last remaining buffer
  vuint32m8_t vx_u;
  qcp_p_vreinterpret_v_f32m8_u32m8(&vx_u, &vx);
  vuint16m4_t vsignh;
  qcp_p_vnsrl_wx_u16m4(&vsignh, &vx_u, 16, vl);

  vfloat32m8_t vabsx;
  qcp_p_vfabs_v_f32m8(&vabsx, &vx, vl);
  vuint32m8_t vabsx_u;
  qcp_p_vreinterpret_v_f32m8_u32m8(&vabsx_u, &vabsx);

  vuint32m8_t vbias;
  qcp_p_vadd_vx_u32m8(&vbias, &vabsx_u, UINT32_C(0x07800000), vl);
  vfloat32m8_t vf;
  qcp_p_vfmul_vf_f32m8(&vf, &vabsx, 5192296858534827628530496329220096.0f, vl);
  
  vuint32m8_t qcpv_t8;
  qcp_p_vand_vx_u32m8(&qcpv_t8, &vbias, UINT32_C(0x7F800000), vl);
  qcp_p_copy_vuint32m8_t(&vbias, &qcpv_t8);
  vuint32m8_t qcpv_t9;
  qcp_p_vmaxu_vx_u32m8(&qcpv_t9, &vbias, UINT32_C(0x40000000), vl);
  qcp_p_copy_vuint32m8_t(&vbias, &qcpv_t9);
  
  vfloat32m8_t vbias_f;
  qcp_p_vreinterpret_v_u32m8_f32m8(&vbias_f, &vbias);
  vfloat32m8_t qcpv_t10;
  qcp_p_vfmadd_vf_f32m8(&qcpv_t10, &vf, 7.7037197775489434122239117703397092741524065928615527809597551822662353515625e-34f, &vbias_f, vl);
  qcp_p_copy_vfloat32m8_t(&vf, &qcpv_t10);
  vuint32m8_t vf_u;
  qcp_p_vreinterpret_v_f32m8_u32m8(&vf_u, &vf);

  vuint16m4_t vexph;
  qcp_p_vnsrl_wx_u16m4(&vexph, &vf_u, 13, vl);
  vuint16m4_t vmanth;
  qcp_p_vnsrl_wx_u16m4(&vmanth, &vf_u, 0, vl);
  
  vuint16m4_t qcpv_t11;
  qcp_p_vand_vx_u16m4(&qcpv_t11, &vexph, UINT16_C(0x7C00), vl);
  qcp_p_copy_vuint16m4_t(&vexph, &qcpv_t11);
  vuint16m4_t qcpv_t12;
  qcp_p_vand_vx_u16m4(&qcpv_t12, &vmanth, UINT16_C(0x0FFF), vl);
  qcp_p_copy_vuint16m4_t(&vmanth, &qcpv_t12);
  vuint16m4_t qcpv_t13;
  qcp_p_vand_vx_u16m4(&qcpv_t13, &vsignh, UINT16_C(0x8000), vl);
  qcp_p_copy_vuint16m4_t(&vsignh, &qcpv_t13);

  vuint16m4_t vh;
  qcp_p_vadd_vv_u16m4(&vh, &vmanth, &vexph, vl);
  vuint16m4_t qcpv_t14;
  qcp_p_vor_vv_u16m4(&qcpv_t14, &vh, &vsignh, vl);
  qcp_p_copy_vuint16m4_t(&vh, &qcpv_t14);

  qcp_p_vse16_v_u16m4(output + i - vl, &vh, vl);
}
