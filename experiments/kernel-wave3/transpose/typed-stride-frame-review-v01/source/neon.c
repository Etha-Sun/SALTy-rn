/*@
  requires mod_width: 0<block_width<=SIZE_MAX/32;
  requires mod_height: 0<block_height<=SIZE_MAX/32;
  requires mod_input_stride: 4<=input_stride<=PTRDIFF_MAX && input_stride%4==0;
  requires mod_output_stride: 4<=output_stride<=PTRDIFF_MAX && output_stride%4==0;
  requires mod_input_row: block_width<=input_stride/4<=SIZE_MAX/8;
  requires mod_output_row: block_height<=output_stride/4<=SIZE_MAX/8;
  requires mod_input_extent: block_height*(input_stride/4)+1<=SIZE_MAX/8;
  requires mod_output_extent: block_width*(output_stride/4)<=SIZE_MAX/8;
  requires mod_input_memory: \valid_read(input+(0..block_height*(input_stride/4)));
  requires mod_output_memory: \valid(output+(0..block_width*(output_stride/4)-1));
  requires mod_separated: \separated(input+(0..block_height*(input_stride/4)),output+(0..block_width*(output_stride/4)-1));
  terminates \true;
  assigns output[0..block_width*(output_stride/4)-1];
  ensures kernel_rows: \forall integer c,r; 0<=c<\at(block_width,Pre) && 0<=r<\at(block_height,Pre) ==>
    \at(output,Pre)[c*(\at(output_stride,Pre)/4)+r]==\at(input[r*(input_stride/4)+c],Pre);
  ensures kernel_padding: \forall integer c,r; 0<=c<\at(block_width,Pre) && \at(block_height,Pre)<=r<\at(output_stride,Pre)/4 ==>
    \at(output,Pre)[c*(\at(output_stride,Pre)/4)+r]==\at(output[c*(output_stride/4)+r],Pre);
  ensures kernel_input_frame: \forall integer j; 0<=j<=\at(block_height,Pre)*(\at(input_stride,Pre)/4) ==>
    \at(input,Pre)[j]==\at(input[j],Pre);
*/
void test_neon(
    const uint32_t* input,
    uint32_t* output,
    size_t input_stride,
    size_t output_stride,
    size_t block_width,
    size_t block_height) XNN_OOB_READS
{
  /*@ ghost const uint32_t *src0=input; */
  /*@ ghost uint32_t *dst0=output; */
  /*@ ghost size_t W=block_width,H=block_height,IS=input_stride/4,OS=output_stride/4; */
  /*@ ghost IntegrationNeonEntry: ; */
  /*@ assert input_stride==4*IS && output_stride==4*OS; */
#line 9 "./neon.c"
#line 9 "./neon.c"
#line 9 "./neon.c"
  assert(block_width == 1 || output_stride >= block_height * sizeof(uint32_t));
#line 10 "./neon.c"
#line 10 "./neon.c"
#line 10 "./neon.c"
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
  /*@ assert i1==src0+IS; */
  /*@ assert o1==dst0+OS; */

  /*@ loop invariant 0<block_width<=W;
      loop invariant (W-block_width)%2==0;
      loop invariant i0==src0+(W-block_width);
      loop invariant i1==src0+(W-block_width)+IS;
      loop invariant o0==dst0+(W-block_width)*OS;
      loop invariant \forall integer c,r; 0<=c<W-block_width && 0<=r<H ==> dst0[c*OS+r]==src0[r*IS+c];
      loop invariant \forall integer c,r; 0<=c<W && H<=r<OS ==> dst0[c*OS+r]==\at(output,IntegrationNeonEntry)[c*OS+r];
      loop assigns block_width,i0,i1,o0,o1,dst0[0..W*OS-1];
      loop variant block_width;
  */
  do {
    if XNN_UNPREDICTABLE(block_width < 2) {
      o1 = o0;
    }
    size_t bh = block_height;
    /*@ loop invariant 0<=bh<=H && (H-bh)%2==0;
        loop invariant i0==src0+(W-block_width)+(H-bh)*IS;
        loop invariant i1==src0+(W-block_width)+(H-bh+1)*IS;
        loop invariant o0==dst0+(W-block_width)*OS+(H-bh);
        loop invariant o1==(block_width<2?o0:dst0+(W-block_width+1)*OS+(H-bh));
        loop invariant \forall integer c,r; W-block_width<=c<W && c<W-block_width+2 && 0<=r<H-bh ==> dst0[c*OS+r]==src0[r*IS+c];
        loop invariant \forall integer c,r; W-block_width<=c<W && c<W-block_width+2 && H<=r<OS ==> dst0[c*OS+r]==\at(output,IntegrationNeonEntry)[c*OS+r];
        loop assigns bh,i0,i1,o0,o1,dst0[0..W*OS-1];
        loop variant bh;
    */
    for (; bh >= 2; bh -= 2) {
      const uint32x2_t v1_0 = vld1_u32(i0); i0 = (uint32_t*) ((uintptr_t) i0 + input_offset);
      const uint32x2_t v1_1 = vld1_u32(i1); i1 = (uint32_t*) ((uintptr_t) i1 + input_offset);

      const uint32x2x2_t v0_0 = vzip_u32(v1_0, v1_1);


      vst1_u32(o1, v0_0.val[1]); o1 = (uint32_t*) ((uintptr_t) o1 + tile_hbytes);
      vst1_u32(o0, v0_0.val[0]); o0 = (uint32_t*) ((uintptr_t) o0 + tile_hbytes);
    }

    if (bh != 0) {
      const uint32x2_t v1_0 = vld1_u32(i0);
      const uint32x2_t v1_1 = vmov_n_u32(0);

      const uint32x2x2_t v0_0 = vzip_u32(v1_0, v1_1);


      uint32x2_t v0_low = v0_0.val[0];
      uint32x2_t v1_low = v0_0.val[1];

      if (bh & 1) {
        vst1_lane_u32(o1, v1_low, 0);
        vst1_lane_u32(o0, v0_low, 0);
      }
    }

    i0 = (const uint32_t*) ((uintptr_t) i0 + input_reset);
    i1 = (const uint32_t*) ((uintptr_t) i0 + input_stride);
    o0 = (uint32_t*) ((uintptr_t) o0 + output_reset);
    o1 = (uint32_t*) ((uintptr_t) o1 + output_reset);
    block_width = doz(block_width, tile_width);
  } while (block_width != 0);
}
