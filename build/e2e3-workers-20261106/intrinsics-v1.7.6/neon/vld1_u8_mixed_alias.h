/* QCP only: include after neon_contracts.h and before the unchanged lowered unit.
   Load u8_mixed.strategies explicitly and map its directory with -slp.
   Expand with cpp -P -CC. Native code continues to call the original intrinsic. */
#define qcpo_vld1_u8 qcpo_vld1_u8_mixed
