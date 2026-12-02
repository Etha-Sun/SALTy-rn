# W27：E3-38 f32-vcmul NEON ↔ FMA3

开始前先读 `E3-COMMON.zh-CN.md`、`PROOF-GUIDE.zh-CN.md`，以及 COMMON-RULES 里的 B1 条款和"NEON 单元的生成方式"一节。

## 配对
- A = `src/f32-vcmul/gen/f32-vcmul-neon-u8.c`（`cmul-config.c:50`）
- B = `src/f32-vcmul/gen/f32-vcmul-fma3-u16.c`（`:62`）

要先核对的分歧：复数乘法中哪一个乘积是融合的（NEON 用 mul + fma，FMA3 用 fmadd/fmsub），操作数顺序，尾部，OOB 读。按推断，两边可能相差一次舍入。

## 任务
1. **差分。** 把实部、虚部作为两个输入，覆盖特殊值和大量随机值，再加上整核在各种长度和尾部下的对比。
   - 如果不等价：按 L1–L3 写出最小反例（`Cex.v`），说清是哪一个乘积的融合不同、差多少 ulp，然后判断 XNNPACK 的测试容差（`test/` 里 vcmul 的 tester）是否允许这种差异。差异合法时，写成"合法的数值策略差异"，不当作 bug。
   - 如果只在 NaN 上不同：与 P-NaN 相关，标 `[VEKTO-C-候选]`。
2. **证明。** 证明相等，或证明在条件下相等。
   - NEON 一侧用 v1.12 的 neon-xc 配置。
   - x86 一侧用仓库当前的工具；遇到工具缺口就停下等工具，报告缺口，不要手改源码。
   - 如果两边确实相差一次舍入，就不硬证等价，转而证明"两边各自等于具名 Coq 函数 `cmul_neon`、`cmul_fma3`"，再加上反例。这部分的形式等你回报后由我决定。
3. **交付。** 按 E3-COMMON 的标准交付；包要自足，树哈希不能包含构建产物（`.vo`、`.glob`、`.aux`）。
