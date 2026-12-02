/* QCP-only unsigned64 stride binding. Include AFTER the canonical contract
 * declarations and BEFORE the unchanged lowered caller.
 * Run cpp -P -CC on the assembled unit before QCP (raw QCP does not expand
 * these object-like aliases as a full C preprocessor would). Do not use in native
 * builds: their original RVV intrinsic API already performs the LP64 conversion.
 * Semantics: see README-ustride.md; no C unsigned64-to-signed64 cast is introduced.
 */
#define qcp_p_vlse32_v_u32m2 qcp_p_vlse32_v_u32m2_ustride
#define qcp_p_vlsseg2e32_v_u32m2x2 qcp_p_vlsseg2e32_v_u32m2x2_ustride
#define qcp_p_vlsseg3e32_v_u32m2x3 qcp_p_vlsseg3e32_v_u32m2x3_ustride
#define qcp_p_vlsseg4e32_v_u32m2x4 qcp_p_vlsseg4e32_v_u32m2x4_ustride
#define qcp_p_vsse32_v_u32m2 qcp_p_vsse32_v_u32m2_ustride
