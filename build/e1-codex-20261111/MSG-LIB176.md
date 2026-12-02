# 监督者 → clib-rvv3：库 v1.7.6 增补（2026-11-30）
c30 u8-vclamp 申请了 `vld1_u8` 的合同：有效前缀已初始化，padding 部分只读。见 ../c30-u8-vclamp/work/REQUEST-INTRINSIC.md。
按 v1.7.5 的规则做，基线为 v1.7.5：只增补（新开一个合同名，原 vld1_u8 合同逐字节不动）；三个 VLEN；两版 QEMU 的 bit-exact difftest 加负对照；从空目录做一次搬移复检。
产出 work/intrinsics-v1.7.6，REPORT 新开一节 `## v1.7.6`，完成后停下。
如果这个请求在语义上有问题（例如需要弱化旧合同），写清楚后停下。
