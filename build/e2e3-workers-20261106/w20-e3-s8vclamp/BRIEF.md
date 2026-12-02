# W20：E3-34 s8-vclamp / u8-vclamp NEON ↔ AVX2

开始前读 `E3-COMMON.zh-CN.md` 和 `PROOF-GUIDE.zh-CN.md`。

## 配对
- **s8**：A = `src/s8-vclamp/s8-vclamp-neon-u64.c`，注册在 `unary-elementwise-config.c:3200`；B = `src/s8-vclamp/s8-vclamp-avx2-u128.c`，注册在 `:3222`。
- **u8**：u8-vclamp 的对应两个文件，注册行自己查。
- 两边都是手写代码，不是同一个模板。值是精确整数，所以要先核对的是尾部处理、越界读（是否依赖 `XNN_OOB_READS`，可参照 C-011 / C-015 的写法）、`params` 的初始化（`xnn_init_qs8_clamp_scalar_params`），以及 min/max 的先后顺序。

## 任务
1. **契约核对与差分。** 先做 s8：在所有 batch 长度（覆盖 1..300，以及各种尾部情况）下，对 min/max 参数做穷举或大规模随机测试，再加整块调用。NEON 在 qemu-aarch64 上跑，AVX2 在本机原生跑。
   - 不相等时按 L1–L3 处理：原版"不等价"作为主结果保留。
   - 只有 XNNPACK 自己的契约给出依据时，才能加条件；加的条件都标 `[VEKTO-C-候选]`。
2. **证明 s8，再做 u8。** u8 尽量参数化复用 s8 的包，差别放进具名函数。
   - x86 侧使用仓库当前的规则工具（v1.10 起，X-C）。
   - NEON 侧注意 QCP 缺陷 B1：按值结构体形参 + `/*@ where v=&x */` 时，被调函数的 Require 在调用后不会被消耗，VC 左端会自相矛盾，这样证出的 VC 不算数。详见 `w13-e3-vtanh/work/blockers/neon-byvalue-store/`。NEON 的 X-C 已批准，由 W05 实现。工具出来之前，先做差分和 x86 侧；NEON 单元等工具出来后，用工具输出生成。
   - W12（f32-vclamp NEON↔AVX2）的合同库和桥可以参考。
3. **交付。** 标准同 E3-COMMON：从空目录跑 `proof/check.py`，rc=0，门禁齐全。包必须自足，不引用包外路径。
