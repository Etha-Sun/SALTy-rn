/* Run only the integer providers used by this kernel, using library test bodies. */
#define main unused_library_main
#include NEON_LIBRARY_DT
#undef main
int main(void) {
 NRANDOM = 128;
 run_vdupq_n_s8(); run_vmaxq_s8(); run_vminq_s8(); run_vmax_s8(); run_vmin_s8();
 run_vget_low_s8(); run_vext_s8(); run_vreinterpret_u16_s8(); run_vreinterpret_u32_s8();
 run_vld1q_s8(); run_vld1_s8(); run_vst1q_s8(); run_vst1_s8();
 run_vst1_lane_s8(); run_vst1_lane_u16_sb(); run_vst1_lane_u32_sb();
 return 0;
}
