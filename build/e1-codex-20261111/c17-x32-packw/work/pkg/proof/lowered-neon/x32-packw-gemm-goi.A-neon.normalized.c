/*
no params struct: const void* params (unused)
*/

void test_neon(
  size_t g,
  size_t nc,
  size_t kc,
  size_t nr,
  size_t kr,
  size_t sr,
  const uint32_t* weights,
  const uint32_t* bias,
  const void* scale,
  uint32_t* packed_weights,
  size_t extra_bytes,
  const void* params)
{
  assert(g != 0);
  assert(nc != 0);
  assert(kc != 0);
  assert(nr == 2);
  assert(kr == 1);
  assert(sr == 1);
  assert(weights != NULL);
  assert(packed_weights != NULL);

  uint32x2x2_t v00;
  { uint32x2_t qcpv_t1;
  qcpo_vdup_n_u32(&qcpv_t1, 0); qcpo_tuple_set_uint32x2x2_t(&v00, &qcpv_t1, 0) /*@ where(partial) */; }
  { uint32x2_t qcpv_t2;
  qcpo_vdup_n_u32(&qcpv_t2, 0); qcpo_tuple_set_uint32x2x2_t(&v00, &qcpv_t2, 1) /*@ where(partial) */; }

  do {
    // NC main loop multiple of 2
    const uint32_t* w0 = weights;
    size_t n = nc;

    for (; n >= 2; n -= 2) {
      if XNN_LIKELY(bias != NULL) {
        uint32x2_t vb0;
        qcpo_vld1_u32(&vb0, bias); bias += 2;
        qcpo_vst1_u32(packed_weights, &vb0); packed_weights += 2;
      } else {
        uint32x2_t vzero;
        qcpo_vmov_n_u32(&vzero, 0);
        qcpo_vst1_u32(packed_weights, &vzero); packed_weights += 2;
      }

      const uint32_t* w1 = w0 + kc;

      // KC main loop multiple of 2
      size_t k = kc;
      for (; k >= 2; k -= 2) {
        {
          uint32x2x2_t qcpv_t10;
          qcpo_vld2_lane_u32(&qcpv_t10, w0, &v00, 0);
          qcp_copy_uint32x2x2_t(&v00, &qcpv_t10);
        } w0 += 2;
        {
          uint32x2x2_t qcpv_t11;
          qcpo_vld2_lane_u32(&qcpv_t11, w1, &v00, 1);
          qcp_copy_uint32x2x2_t(&v00, &qcpv_t11);
        } w1 += 2;
        uint32x2_t qcpv_t3; qcpo_tuple_get_uint32x2x2_t(&qcpv_t3, &v00, 0); qcpo_vst1_u32(packed_weights + 0, &qcpv_t3);
        uint32x2_t qcpv_t4; qcpo_tuple_get_uint32x2x2_t(&qcpv_t4, &v00, 1); qcpo_vst1_u32(packed_weights + 2, &qcpv_t4);
        packed_weights += 4;
      }

      // KC remainder
      for (; k != 0; --k) {
        { uint32x2_t qcpv_t5; qcpo_tuple_get_uint32x2x2_t(&qcpv_t5, &v00, 0); uint32x2_t qcpv_t6;
        qcpo_vld1_lane_u32(&qcpv_t6, w0, &qcpv_t5, 0); qcpo_tuple_set_uint32x2x2_t(&v00, &qcpv_t6, 0) /*@ where(partial) */; }  w0 += 1;
        { uint32x2_t qcpv_t7; qcpo_tuple_get_uint32x2x2_t(&qcpv_t7, &v00, 0); uint32x2_t qcpv_t8;
        qcpo_vld1_lane_u32(&qcpv_t8, w1, &qcpv_t7, 1); qcpo_tuple_set_uint32x2x2_t(&v00, &qcpv_t8, 0) /*@ where(partial) */; }  w1 += 1;
        uint32x2_t qcpv_t9; qcpo_tuple_get_uint32x2x2_t(&qcpv_t9, &v00, 0); qcpo_vst1_u32(packed_weights + 0, &qcpv_t9);
        packed_weights += 2;
      }
      packed_weights = (uint32_t*) ((uintptr_t) packed_weights + extra_bytes);
      w0 = w1;
    }

    if XNN_UNLIKELY(n != 0) {
      // NC remainder of 1
      if XNN_LIKELY(bias != NULL) {
        *packed_weights = *bias; bias += 1;
      } else {
        uint32x2_t vzero;
        qcpo_vmov_n_u32(&vzero, 0);
        qcpo_vst1_u32(packed_weights + 0, &vzero);
      }
      packed_weights += 2;
      size_t k = kc;
      do {
        *packed_weights = *w0; w0 += 1;
        packed_weights += 2;
        k -= 1;  /* R15: moved from the do-while condition */
      } while (k != 0);
      packed_weights = (uint32_t*) ((uintptr_t) packed_weights + extra_bytes);
    }
    weights += nc * kc;
    g -= 1;  /* R15: moved from the do-while condition */
  } while (g != 0);
}
