# W13：E3-01 f32-vtanh NEON ↔ FMA3（正对照）

见 `E3-COMMON.zh-CN.md`。
- A：`src/f32-vtanh/gen/f32-vtanh-neon-rational-9-8-div.c`（`unary-elementwise-config.c:2307`）
- B：`src/f32-vtanh/gen/f32-vtanh-fma3-rational-9-8-div.c`（`unary-elementwise-config.c:2321`）
- 同一模板 `src/f32-vtanh/rational-9-8.c.in`，两侧 `XNN_SIMD_HAS_NATIVE_FMA=1`（同样的 clamp 常数），除法都是 IEEE div。params：`xnn_f32_default_params` / NULL。
- 先查的分歧点：NaN 经过 `xnn_min_f32(vmax_x, x)`（`vminq` 传播 NaN；`_mm256_min_ps` 返回第二个操作数 = x，也是 NaN）；尾部（NEON load_tail + OOB 读 vs AVX maskload）；编译器是否把显式 mul/add 收缩成 FMA（两侧都要固定 `-ffp-contract=off` 语义，证明按源码的显式 fma/mul/add）。
- 预期：除 NaN payload 外逐位相等。差分时对全部 2^32 个 binary32 输入做穷举（参考 W09 `w09-e2-f32velu/work/target-gen/run_exh_sharded.sh` 的分块哈希做法）。
- 有理函数的 lane 级相等是证明核心：两侧 lane 函数在 Coq 里应当是同一个表达式（同常数、同 FMA 位置），争取做成"同一具名函数"从而桥接引理是平凡的。
