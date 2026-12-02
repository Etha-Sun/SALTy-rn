# W17：E3-33 扩展——s8/u8 rminmax 全家 NEON ↔ RVV（原版反例 + 修复版证明）

见 `E3-COMMON.zh-CN.md`、`PROOF-GUIDE.zh-CN.md`。

## 背景
- W04 已批准：s8-rmax NEON 原版 ≡ RVV 修复版 V-006（`w04-e3-s8rmax/work/`，VLEN 128/256/512）。
- W11 确认 XNN-003 是一族（`research/bugs/xnnpack/XNN-003-…/README.zh-CN.md` 末节）：s8/u8 的 rmin、rmax、rminmax 共 6 个 RVV kernel（模板 `src/s8-rminmax/rvv.c.in`）都受影响；`_tu` 修复提案在 `w11-bug-siblings/work/variants/`。

## 任务
对其余 5 个 kernel（s8-rmin、s8-rminmax、u8-rmin、u8-rmax、u8-rminmax）：
1. A = XNNPACK NEON 原版（各自在 `reduce-config.c` 的注册项，逐字节进 `impl/`），B = XNNPACK RVV 原版。差分确认原版 A≠B 的最小反例（`rvv_ta_all_1s=true`），作为主结果保留。
2. B_fixed = 只把累加更新改成 `_tu` 的版本（与 W11 `variants/` 一致，放 `variants/`，记 sha256），证明 A ≡ B_fixed，VLEN 128/256/512，`proof/check.py` 从空目录 rc=0。
3. **最大限度复用 W04 的包**（check.py、gates、单元生成、桥、见证、RVV 合同），把它参数化成一个包族或一个多 kernel 包；s8/u8 的差别（有符号/无符号比较、初值）进具名函数。NEON 侧若被规则工具拒绝（W04 当时遇到 R23），按 v1.10 的现状处理并报告。
4. 先做 u8-rmin（W11 发现"覆盖已累计 lane"的那个），再做其余。
