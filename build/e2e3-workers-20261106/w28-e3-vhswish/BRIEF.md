# W28：E3-37 f32-vhswish NEON ↔ RVV

开始前先读这几份：`E3-COMMON.zh-CN.md`、`PROOF-GUIDE.zh-CN.md`，以及 COMMON-RULES 里的 B1 条款和"NEON 单元的生成方式"一节。

## 配对
- A = `src/f32-vhswish/gen/f32-vhswish-neon.c`（`unary-elementwise-config.c:1281`）
- B = `src/f32-vhswish/gen/f32-vhswish-rvv-u4v.c`（`:1327`）
- HVX 不做。

要先核对的分歧点：
- min/max 钳位遇到 NaN 时的行为（参照 W23 的报告和 XNN-005，看操作数谁在前）；
- 融合乘加与先乘后加的区别；
- RVV 的 vsetvl 与尾部处理；
- NEON 尾部的多读（依据与 C-015 相同）。

## 任务
1. **差分。** 单 lane 做 2^32 穷举。RVV 在 qemu 上跑 VLEN 128/256/512，NEON 用 qemu-aarch64；另外跑整核的各种长度。
   - 不等价时按 L1–L3 写最小反例（`Cex.v`）。
   - 只在 NaN 上不同的：标 `[VEKTO-C-候选]`，等用户对 P-NaN 的决定。
   - 舍入不同的：判断是否在 XNNPACK 测试容差内。
2. **证明。** 证明相等，或证明在条件下相等。
   - 两侧都用仓库当前的工具。NEON 用 `--preprocessed` 加 neon-xc 配置；RVV 用默认配置。
   - RVV 需在 VLEN 128/256/512 下各证一次。
   - 遇到工具缺口时停下报告，不要手改源码。
3. **交付。** 标准同 E3-COMMON。包要自足；树哈希不能包含构建产物；交包前跑 B1 扫描。
