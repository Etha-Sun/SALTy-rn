# W21：E3-10 f32-rmax NEON ↔ AVX

开始前读 `E3-COMMON.zh-CN.md` 和 `PROOF-GUIDE.zh-CN.md`。

## 配对
- A = `src/f32-rminmax/gen/f32-rmax-neon-u16-acc4.c`（`reduce-config.c:913`）。
- B = `src/f32-rminmax/gen/f32-rmax-avx-u32-acc4.c`（`:927`）。
- 两边来自同一模板 `src/f32-rminmax/simd.c.in`。
- HVX（`f32-rmax-hvx-u64-acc2.c`，`:974`）先不做。

要先核对的分歧点：
- **NaN**：`vmaxq_f32` 传播 NaN；`_mm256_max_ps` 在有 NaN 时返回第二个操作数。
- **±0**：两边对 ±0 的取舍。
- **acc4 的合并顺序**：max 满足结合律，但 NaN 和 ±0 的情况要逐个核实。
- **尾部**：NEON 是否依赖 `XNN_OOB_READS`，AVX 用 maskload 或 `load_tail`。
- **初值**：取自 `output[0]` 还是 `-inf`。

## 复用
**W14**（`w14-e3-f32rmax/`，E3-09 f32-rmax NEON↔RVV）在做同一个 NEON kernel。可以复用的部分：
- NEON lane 函数；
- 观察关系（在无 NaN 条件下用 `same_bits`）；
- 反例写法：n=1、Init=NaN。

只读复制到你自己的 `work/` 里，不改 W14 的目录。

## 任务
1. **差分。** 跑整核差分，覆盖 NaN、±0、±Inf 和各种长度。如果不等价，按 L1–L3 写出最小反例（`Cex.v`），原版"不等价"作为主结果保留。条件只能以 XNNPACK 自己的契约为依据，并标 `[VEKTO-C-候选]`。
2. **证明。**
   - **x86 一侧**用仓库当前的规则工具（v1.10 起，X-C）。
   - **NEON 一侧注意 QCP 缺陷 B1。** 被调函数有按值结构体形参、调用处带 `/*@ where v=&x */` 时，被调函数 Require 的原子在调用后不被消耗，VC 左端会自相矛盾（见 `w13-e3-vtanh/work/blockers/neon-byvalue-store/`）。这种矛盾前提下证出的 VC 不算数。NEON 的 X-C 已批准，由 W05 实现。工具出来之前，先做差分、x86 单元和 lane 层；NEON 单元等工具出来后再生成。
   - **工具缺口**：如果遇到 W14 报告过的缺口（R35 逗号增量、R36 裸条件），等工具支持，不手改源码。
3. **交付。** 标准同 E3-COMMON。包必须自足，不引用包外路径。
