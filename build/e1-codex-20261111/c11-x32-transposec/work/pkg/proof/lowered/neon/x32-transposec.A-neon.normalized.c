void test_neon(
    const uint32_t* input,
    uint32_t* output,
    size_t input_stride,
    size_t output_stride,
    size_t block_width,
    size_t block_height) XNN_OOB_READS
{
  assert(block_width == 1 || output_stride >= block_height * sizeof(uint32_t));
  assert(block_height == 1 || input_stride >= block_width * sizeof(uint32_t));

  const size_t tile_height = 2;
  const size_t tile_width = 2;
  const size_t tile_hbytes = tile_height * sizeof(uint32_t);
  const size_t tile_wbytes = tile_width * sizeof(uint32_t);
  const size_t input_reset = tile_wbytes - round_down_po2(block_height, tile_height) * input_stride;
  const size_t input_offset = tile_height * input_stride;
  const size_t output_reset = tile_width * output_stride - round_down_po2(block_height, 2) * sizeof(uint32_t);

  const uint32_t* i0 = input;
  const uint32_t* i1 = (const uint32_t*) ((uintptr_t) i0 + input_stride);
  uint32_t* o0 = (uint32_t*) output;
  uint32_t* o1 = (uint32_t*) ((uintptr_t) o0 + output_stride);

  do {
    if XNN_UNPREDICTABLE(block_width < 2) {
      o1 = o0;
    }
    size_t bh = block_height;
    for (; bh >= 2; bh -= 2) {
      uint32x2_t v1_0;
      qcpo_vld1_u32(&v1_0, i0); i0 = (uint32_t*) ((uintptr_t) i0 + input_offset);
      uint32x2_t v1_1;
      qcpo_vld1_u32(&v1_1, i1); i1 = (uint32_t*) ((uintptr_t) i1 + input_offset);

      uint32x2x2_t v0_0;
      qcpo_vzip_u32(&v0_0, &v1_0, &v1_1);


      uint32x2_t qcpv_t1; qcpo_tuple_get_uint32x2x2_t(&qcpv_t1, &v0_0, 1); qcpo_vst1_u32(o1, &qcpv_t1); o1 = (uint32_t*) ((uintptr_t) o1 + tile_hbytes);
      uint32x2_t qcpv_t2; qcpo_tuple_get_uint32x2x2_t(&qcpv_t2, &v0_0, 0); qcpo_vst1_u32(o0, &qcpv_t2); o0 = (uint32_t*) ((uintptr_t) o0 + tile_hbytes);
    }

    if (bh != 0) {
      uint32x2_t v1_0;
      qcpo_vld1_u32(&v1_0, i0);
      uint32x2_t v1_1;
      qcpo_vmov_n_u32(&v1_1, 0);

      uint32x2x2_t v0_0;
      qcpo_vzip_u32(&v0_0, &v1_0, &v1_1);


      uint32x2_t qcpv_t3; qcpo_tuple_get_uint32x2x2_t(&qcpv_t3, &v0_0, 0); uint32x2_t v0_low;
      qcp_copy_uint32x2_t(&v0_low, &qcpv_t3);
      uint32x2_t qcpv_t4; qcpo_tuple_get_uint32x2x2_t(&qcpv_t4, &v0_0, 1); uint32x2_t v1_low;
      qcp_copy_uint32x2_t(&v1_low, &qcpv_t4);

      if (bh & 1) {
        qcpo_vst1_lane_u32(o1, &v1_low, 0);
        qcpo_vst1_lane_u32(o0, &v0_low, 0);
      }
    }

    i0 = (const uint32_t*) ((uintptr_t) i0 + input_reset);
    i1 = (const uint32_t*) ((uintptr_t) i0 + input_stride);
    o0 = (uint32_t*) ((uintptr_t) o0 + output_reset);
    o1 = (uint32_t*) ((uintptr_t) o1 + output_reset);
    block_width = doz(block_width, tile_width);
  } while (block_width != 0);
}
