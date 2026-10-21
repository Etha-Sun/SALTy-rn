/*@ ghost
/@ requires pa_bounds: 0<bw<=W && 0<bh<=H<=OS && 0<vl<=bw;
    requires pa_stride: OS==stride/4;
    terminates \true; assigns \nothing;
    ensures pa_span: 0<1+(vl-1)*OS && (W-bw)*OS+(H-bh)+1+(vl-1)*OS<=W*OS;
    ensures pa_index: \forall integer j; 0<=j<vl ==> (W-bw+j)*OS+(H-bh)==(W-bw)*OS+(H-bh)+j*(stride/4);
@/
static void proof_transpose_algebra(size_t W,size_t bw,size_t H,size_t bh,size_t OS,size_t vl,size_t stride) {}
/@ requires ps_original: \separated(src+(0..H*IS),dst+(0..W*OS-1));
    requires ps_bounds: 0<bw<=W && 0<bh<=H<=OS && 0<vl<=bw;
    terminates \true; assigns \nothing;
    ensures ps_subrange: \separated(src+(0..H*IS),dst+((W-bw)*OS+(H-bh)..(W-bw)*OS+(H-bh)+(vl-1)*OS));
@/
static void proof_transpose_subrange(const uint32_t *src,uint32_t *dst,size_t H,size_t IS,size_t W,size_t OS,size_t bw,size_t bh,size_t vl) {}
*/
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
void test_rvv(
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
  /*@ ghost IntegrationRvvEntry: ; */
  /*@ assert input_stride==4*IS && output_stride==4*OS; */
#line 9 "./rvv.c"
#line 9 "./rvv.c"
#line 9 "./rvv.c"
  assert(block_width == 1 || output_stride >= block_height * sizeof(uint32_t));
#line 10 "./rvv.c"
#line 10 "./rvv.c"
#line 10 "./rvv.c"
  assert(block_height == 1 || input_stride >= block_width * sizeof(uint32_t));

  size_t bw = block_width;
  /*@ loop invariant 0<=bw<=W;
      loop invariant integration_input_allocation: \valid_read(src0+(0..H*IS));
      loop invariant integration_output_allocation: \valid(dst0+(0..W*OS-1));
      loop invariant integration_future_columns: \forall integer c,r; W-bw<=c<W && 0<=r<OS ==> dst0[c*OS+r]==\at(output,IntegrationRvvEntry)[c*OS+r];
      loop invariant pilot_outer_input_pointer: input==src0+(W-bw);
      loop invariant pilot_outer_output_pointer: output==dst0+(W-bw)*OS;
      loop invariant \forall integer c,r; 0<=c<W-bw && 0<=r<H ==> dst0[c*OS+r]==src0[r*IS+c];
      loop invariant \forall integer c,r; 0<=c<W && H<=r<OS ==> dst0[c*OS+r]==\at(output,IntegrationRvvEntry)[c*OS+r];
      loop assigns bw,input,output,dst0[0..W*OS-1];
      loop variant bw;
  */
  while (bw > 0) {
    size_t vl = __riscv_vsetvl_e32m8(bw);
    /*@ assert integration_vl_exact: vl==(bw<32?bw:32); */
    /*@ assert integration_vl_positive: 0<vl && vl<=bw && vl<=32; */
    const uint32_t* i = input;
    uint32_t* o = output;
    size_t bh = block_height;
    
    /*@ loop invariant 0<=bh<=H;
        loop invariant integration_completed_columns: \forall integer c,r; 0<=c<W-bw && 0<=r<H ==> dst0[c*OS+r]==src0[r*IS+c];
        loop invariant integration_future_columns_inner: \forall integer c,r; W-bw+vl<=c<W && 0<=r<OS ==> dst0[c*OS+r]==\at(output,IntegrationRvvEntry)[c*OS+r];
        loop invariant 0<vl<=bw && vl<=32;
        loop invariant pilot_inner_input_pointer: bh>0 ==> i==src0+(W-bw)+(H-bh)*IS;
        loop invariant pilot_inner_output_pointer: o==dst0+(W-bw)*OS+(H-bh);
        loop invariant \forall integer c,r; W-bw<=c<W && c<W-bw+vl && 0<=r<H-bh ==> dst0[c*OS+r]==src0[r*IS+c];
        loop invariant \forall integer c,r; W-bw<=c<W && c<W-bw+vl && H<=r<OS ==> dst0[c*OS+r]==\at(output,IntegrationRvvEntry)[c*OS+r];
        loop assigns bh,i,o,dst0[0..W*OS-1];
        loop variant bh;
    */
    while (bh > 0) {
      /*@ assert transpose_stride_range: 0<output_stride<=PTRDIFF_MAX; */
      /*@ assert transpose_stride_quotient: OS==output_stride/4; */
      /*@ assert transpose_stride_signed: (ptrdiff_t)output_stride==output_stride; */
      //@ ghost proof_transpose_algebra(W,bw,H,bh,OS,vl,output_stride);
      /*@ assert transpose_store_span: (W-bw)*OS+(H-bh)+1+(vl-1)*OS<=W*OS; */
      /*@ assert transpose_original_separation: \separated(src0+(0..H*IS),dst0+(0..W*OS-1)); */
      //@ ghost proof_transpose_subrange(src0,dst0,H,IS,W,OS,bw,bh,vl);
      //@ ghost TransposeBeforeLoad: ;
      vuint32m8_t v = __riscv_vle32_v_u32m8(i, vl);
      /*@ assert transpose_load_origin: \forall integer j; 0<=j<vl ==> v.lane[j]==\at(src0[(H-bh)*IS+(W-bw+j)],TransposeBeforeLoad); */
      /*@ assert transpose_input_output_separated: \separated(src0+(0..H*IS),o+(0..(vl-1)*(output_stride/4))); */
      /*@ assert transpose_vector_output_separated: \separated(v.lane+(0..31),o+(0..(vl-1)*(output_stride/4))); */
      //@ ghost TransposeBeforeStore: ;
      __riscv_vsse32_v_u32m8(o, output_stride, v, vl);
      /*@ assert transpose_input_frame: \forall integer j; 0<=j<vl ==> src0[(H-bh)*IS+(W-bw+j)]==\at(src0[(H-bh)*IS+(W-bw+j)],TransposeBeforeLoad); */
      /*@ assert transpose_vector_frame: \forall integer j; 0<=j<vl ==> v.lane[j]==\at(v.lane[j],TransposeBeforeStore); */
      /*@ assert transpose_output_index: \forall integer j; 0<=j<vl ==> (W-bw+j)*OS+(H-bh)==(W-bw)*OS+(H-bh)+j*(output_stride/4); */
      /*@ assert transpose_input_index: \forall integer j; 0<=j<vl ==> (H-bh)*IS+(W-bw+j)==(W-bw)+(H-bh)*IS+j; */
      /*@ assert transpose_store_point: \forall integer j; 0<=j<vl ==> dst0[(W-bw+j)*OS+(H-bh)]==v.lane[j]; */
      /*@ assert transpose_load_point: \forall integer j; 0<=j<vl ==> src0[(H-bh)*IS+(W-bw+j)]==v.lane[j]; */
      /*@ assert integration_transpose_row: \forall integer j; 0<=j<vl ==> dst0[(W-bw+j)*OS+(H-bh)]==src0[(H-bh)*IS+(W-bw+j)]; */
      
      if (bh > 1) i += input_stride / sizeof(uint32_t);
      /*@ assert pilot_input_advance: bh>1 ==> i==src0+(W-bw)+(H-bh+1)*IS; */
      o += 1;
      bh -= 1;
    }
    
    input += vl;
    output += vl * (output_stride / sizeof(uint32_t));
    bw -= vl;
  }
}