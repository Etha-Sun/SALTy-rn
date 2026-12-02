# 监督者 → clib-rvv3：库 v1.7.5 增补（2026-11-29）
c34 qu8-f32-vcvt 缺 intrinsic，见 ../c34-qu8-f32-vcvt/work/REQUEST-INTRINSIC*.md（主要是 NEON qcpo_vreinterpretq_u16_s16）。
沿用 v1.7.4 的规则：只做增补，旧合同逐字节一致；三个 VLEN；QEMU 7.2 和 11.1.3 都做 bit-exact difftest；从空目录做一次可搬移复检。
产出 work/intrinsics-v1.7.5，REPORT 新开一节 `## v1.7.5`。完成后停下，由监督者发布。
