# E2/E3 worker ledger（自动生成，勿手改；null = 未知）

墙钟 = 各 run 启动到结束之和（在跑的算到现在；进程已死但没记退出码的算到最后一个事件）；token 来自最后一个 result 的 modelUsage，没有 result 的 run（在跑，或被监督者停掉）用 assistant 消息逐次累加（标 *，只是下限：流式事件里的输出 token 只记首段，严重低估；cache 读写较可靠）；费用是 API 价格估算，不是实际扣费。

| worker | runs | 在跑 | 失败/错误 | 墙钟 h | 输入 tok | 输出 tok | cache 读 tok | cache 写 tok | 估算 USD | 监督者审批 |
|---|---|---|---|---|---|---|---|---|---|---|
| w00-smoke | 3 |  | 0 | 0.02 | 40 | 5909 | 349517 | 107500 | 0.9946 | 未审 |
| w01-v2-template | 1 |  | 0 | 1.58 | 8151 | 239633 | 23258633 | 515849 | 20.885 | approved (template) |
| w02-avx-probe | 4 |  | 1 | 24.07 | 85745* | 1460409* | 352147168* | 7417477* | 150.4064* | approved (conditional, C-018, C-020): E3-22 f32-vlrelu NEON  |
| w03-hvx-probe | 1 |  | 1 | 8.12 | 48279 | 1017334 | 111861465 | 2249106 | 95.6624 | PROBE ONLY (not final): HVX s8-rmax V-007 meets the rmax spe |
| w04-e3-s8rmax | 4 |  | 1 | 10.59 | 57595* | 1221744* | 157277999* | 3603542* | 113.0936* | approved: E3-33 s8-rmax NEON A (original) == RVV B_fixed (V- |
| w05-tool-v15 | 17 |  | 2 | 38.45 | 133877 | 3803469 | 648929179 | 10981478 | 343.8809 | approved; repo at v1.13.0 (v1.10–v1.13 merged after supervis |
| w06-e2-x8lut | 5 |  | 2 | 43.02 | 129855 | 3048840 | 401710158 | 7415720 | 317.0794 | approved (conditional, C1-C3 XNNPACK API preconditions, C-01 |
| w07-e2-qs8vprelu | 6 |  | 3 | 37.16 | 114303 | 2286648 | 324134862 | 6058610 | 247.158 | approved (conditional, C-018 + params-union layout premise): |
| w08-e2-f32ibilinear | 5 |  | 2 | 30.1 | 78355 | 1741250 | 241518893 | 6112715 | 193.6895 | approved (conditional): E2 f32-ibilinear SSE u8 (original) = |
| w09-e2-f32velu | 3 |  | 2 | 29.24 | 15800* | 160590* | 317161721* | 5009733* | 236.1352* | approved (conditional, C-009, C-018): E2 f32-velu AVX2 rr1_l |
| w10-e2-f32vsigmoid | 5 |  | 1 | 29.22 | 41996* | 786649* | 254102436* | 5123830* | 202.8729* | approved: E2 f32-vsigmoid AVX rr2_p5_div_u16 (original) == R |
| w11-bug-siblings | 2 |  | 0 | 0.72 | 4410 | 155619 | 14596638 | 397452 | 13.6949 | approved: XNN-003 family (8 templates / 26 files / 15 regist |
| w12-e3-vclamp | 3 |  | 1 | 17.81 | 76726 | 1465080 | 194081228 | 3880464 | 158.3041 | approved (conditional): E3-34 s8-vclamp and u8-vclamp NEON u |
| w13-e3-vtanh | 4 |  | 3 | 24.51 | 61733* | 868695* | 281847377* | 4284481* | 85.1123* | approved (conditional, C-018, C-023): E3-01 f32-vtanh NEON ( |
| w14-e3-f32rmax | 4 |  | 1 | 11.94 | 85584 | 1303116 | 148419507 | 3684154 | 130.2415 | approved (conditional, C-017): E3-09 f32-rmax NEON u16-acc4  |
| w15-e3-vcopysign | 7 |  | 2 | 12.91 | 81459* | 1300650* | 203610949* | 4636149* | 136.2357* | approved (conditional, C-016, C-018): E3-36 f32-vcopysign NE |
| w16-e3-qs8f32cvt | 4 |  | 1 | 13.29 | 59513 | 1126573 | 188967377 | 3050225 | 110.456 | approved (conditional): E3-25 qs8-f32-vcvt NEON u32 (origina |
| w17-e3-rminmax-family | 2 |  | 0 | 4.43 | 50206 | 628170 | 61804568 | 2281257 | 58.3298 | approved: E3-33 family — s8-rmin, s8-rminmax, u8-rmin, u8-rm |
| w18-qcp-byvalue-audit | 1 |  | 1 | 3.15 | 7105 | 152497 | 25654197 | 487367 | 19.7211 | 未审 |
| w19-e3-vexp | 5 |  | 3 | 38.93 | 30794* | 1799039* | 1076725638* | 4971746* | 164.8014* | approved: E3-03 f32-vexp NEON (original) vs FMA3 (original)  |
| w20-e3-s8vclamp | 3 |  | 3 | 11.15 | 56517* | 993605* | 157422386* | 3184573* | 113.0548* | stopped by supervisor 2026-11-09: duplicate assignment (E3-3 |
| w21-e3-f32rmax-avx | 5 |  | 0 | 6.75 | 73696* | 716031* | 76853560* | 2648290* | 69.2854* | approved (conditional, C-017): E3-10 f32-rmax NEON u16-acc4  |
| w22-e3-f32qs8cvt | 4 |  | 2 | 19.03 | 68938 | 1544985 | 196093736 | 3988234 | 155.7902 | approved (conditional, C-1 zp in [-128,127], C-017, C-018):  |
| w23-nan-clamp-siblings | 2 |  | 1 | 1.63 | 13650 | 171695 | 22972851 | 730585 | 20.4232 | 未审 |
| w24-e3-vsqrt | 1 |  | 0 | 5.38 | 47936 | 833583 | 91593825 | 2121359 | 80.1347 | approved (conditional): E3-18 f32-vsqrt NEON aarch64-sqrt u4 |
| w25-e3-qs8vadd | 4 |  | 1 | 50.84 | 124602 | 2578923 | 333076472 | 6407474 | 265.2254 | approved (conditional, C-018, C-027, C-028): E3-26 qs8-vadd- |
| w26-e3-transposec | 6 |  | 0 | 40.15 | 34928 | 3315168 | 1785091137 | 8302519 | 279.6317 | approved (conditional, C-018, C-022, C-024, C-026): E3-35 x3 |
| w27-e3-vcmul | 2 |  | 1 | 8.0 | 51605 | 638477 | 80393065 | 1775576 | 67.5138 | approved as REFUTED: E3-38 f32-vcmul NEON u8 vs FMA3 u16 NOT |
| w28-e3-vhswish | 2 |  | 2 | 3.95 | 1034* | 6067* | 52503128* | 1519660* | 0.2984* | 未审 |
| w29-e3-f32vclamp | 1 |  | 1 | 3.37 | 986* | 4874* | 46313475* | 1210540* | None* | 未审 |
| w30-intr-x86 | 3 |  | 0 | 5.24 | 3146 | 1894294 | 500050254 | 7222965 | 90.0782 | APPROVED as unified x86 intrinsic library v1 + common-helper |
| w31-intr-neon | 7 |  | 1 | 4.72 | 12080* | 3028691* | 1275347295* | 12002972* | 201.2418* | APPROVED as unified NEON intrinsic library v1 (phase 2) |
| w32-intr-rvv-hvx | 7 |  | 1 | 4.55 | 8978 | 5400378 | 2317185937 | 17859647 | 341.6374 | APPROVED as unified RVV (VLEN 128/256/512) + HVX intrinsic l |
| w33-e2-x32unpool | 9 |  | 3 | 4.29 | 22932* | 3005032* | 1596753699* | 12797918* | 214.6811* | 未审 |
| w34-e2-xxpad | 8 |  | 5 | 13.91 | 18700* | 3935499* | 2111689371* | 15168206* | 293.8992* | 未审 |
| w35-e2-maxpool | 22 |  | 7 | 45.38 | 190643* | 21386525* | 12338989080* | 114427213* | 1887.1028* | 未审 |
| w36-e2-transposec | 25 |  | 8 | 94.02 | 222889* | 37758659* | 22399325287* | 180492806* | 3277.5827* | 未审 |
| w37-e2-x8packw | 24 |  | 4 | 27.16 | 81773* | 17406088* | 8603318842* | 113765435* | 1468.4844* | 未审 |
| w38-e2-vmulcaddc | 7 |  | 4 | 15.22 | 21346* | 3938715* | 2261172485* | 14069001* | 287.1824* | approved (E2): f32-vmulcaddc-minmax x86 SSE source == new RV |
| w39-e2-qu8vprelu | 9 |  | 5 | 17.41 | 11406* | 3156333* | 1583218079* | 18136510* | 253.447* | 未审 |
| w40-e2-lib | 8 |  | 3 | 9.21 | 9246* | 3822747* | 1728887810* | 84054877* | 419.3278* | 未审 |
| w41-e2-tool | 13 |  | 1 | 7.07 | 15854* | 4942481* | 2122490738* | 45921726* | 441.6264* | 未审 |
