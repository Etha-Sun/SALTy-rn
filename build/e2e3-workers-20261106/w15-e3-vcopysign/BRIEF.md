# W15：E3-36 f32-vcopysign NEON ↔ AVX（↔ HVX）

见 `E3-COMMON.zh-CN.md`。
- A：`src/f32-vcopysign/gen/f32-vcopysign-neon.c`（`binary-elementwise-config.c:583`）
- B：`src/f32-vcopysign/gen/f32-vcopysign-avx.c`（`:601`）
- C（加做）：`src/f32-vcopysign/gen/f32-vcopysign-hvx.c`（`:630`）
- 同一模板 `src/f32-vcopysign/copysign.c.in`，纯位运算；观察关系用**逐位相等**（含 NaN payload），预期逐位等价。
- 先做 NEON ≡ AVX；然后 HVX（项目需要更多 HVX 成功例子；HVX 侧用 `--isa hvx`，QEMU Hexagon 差分；遇到 do-while 崩溃走人工补丁流程）。
- 这是便宜的正对照，目标是又快又干净：合同库尽量复用已有的（PROOF-GUIDE），新写的位运算合同要有差分。
