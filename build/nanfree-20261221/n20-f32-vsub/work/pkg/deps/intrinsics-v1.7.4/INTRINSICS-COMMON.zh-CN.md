# 统一 intrinsic 合同库：三个 worker 的共同要求（监督者 2026-11-09 21:40Z，用户已批准安排）

## 背景
按 COMMON-RULES，intrinsic 合同应当"每个 ISA 一个共享库"。实际情况是每个包各写了一套合同。16 个已批准包里共有 331 个被合同化的函数，其中 103 个出现在两个以上的包里，这 103 个里有 78 个在不同包里写法不同。差异有三类：
- 只是命名不同；
- 接口形状不同：缓冲区恰好 N 个，还是 base+偏移；逐字段写，还是写成数组；float lane 还是比特 lane；
- 语义不同。例如 W16 把 `_mm256_mul_ps` 写成关系式，因为 x86 在 0×Inf 时给出非规范 NaN；其他 5 个包写的是确定性函数。

监督者的盘点脚本和结果在 `intrinsics-seed/`：`intr.py`、`show.py`、`inventory-summary.txt`。脚本的 ISA 分类比较粗，只能作参考。

## 范围：16 个已批准包（只读）
路径都相对于 `build/e2e3-workers-20261106/`：
- W02 `w02-avx-probe/work/e3-22-v3`
- W04 `w04-e3-s8rmax/work/pkg-v3`
- W06 `w06-e2-x8lut/work/pkg-v3`
- W07 `w07-e2-qs8vprelu/work/pkg-v3`
- W08 `w08-e2-f32ibilinear/work/pkg-v3`
- W09 `w09-e2-f32velu/work`
- W10 `w10-e2-f32vsigmoid/work/f32-vsigmoid-v3`
- W12 `w12-e3-vclamp/work/pkg-v3`
- W14 `w14-e3-f32rmax/work/pkg-v3`
- W15 `w15-e3-vcopysign/work/relocate-test`
- W16 `w16-e3-qs8f32cvt/work/pkg-v3`
- W17 `w17-e3-rminmax-family/work/pkg-v3`
- W21 `w21-e3-f32rmax-avx/work/pkg-v3`
- W22 `w22-e3-f32qs8cvt/work/pkg-v3`
- W24 `w24-e3-vsqrt/work`
- W27 `w27-e3-vcmul/work`

W13、W19、W25、W26 还在开发，可以只读参考，但不进交叉核对的正式范围。

## 交付物（都放在你自己的 `work/` 里）
1. **盘点** `inventory.json`：本 ISA 的每个被合同化函数，在每个包里的合同原文、合同所在文件、用到的具名 Coq 函数及其定义位置，以及该包的差分测试覆盖情况（用例数，以及是否含 NaN、Inf、±0、非规格数、边界值）。
2. **规范库** `lib/<isa>/`：
   - 一个合同头文件、一个 Coq 模型。每个 intrinsic 只写一个合同，每个 lane 运算只有一个规范 Coq 函数。
   - 统一表示：寄存器按比特 lane 建模（与 R47 的约定一致：f32 用 `UIntArray`，f64 用 `UInt64Array`）。浮点语义写成硬件的真实行为，包括 NaN 的符号和 payload、非规范 NaN、FTZ/DAZ 前提、舍入模式前提。硬件行为不唯一或依赖实现时写成关系式，并写明依据（ISA 手册章节）。
   - 内存接口统一选一种形状，写设计说明：为什么选它，其他形状怎样从它导出。
   - 平凡转发的 `xnn_*` wrapper 按用户 11-07 的方案 b 处理，不进 intrinsic 库。
3. **交叉核对**（最重要）：对每个包里每个具名 Coq 函数，做以下二选一：
   - (a) 在 Coq 里证明它等于规范函数，关系式则证明蕴含或相等，写成引理并编译通过；
   - (b) 给出它与规范函数不一致的具体输入，并在真实指令上执行这个输入，判定哪一方忠实于硬件。

   接口形状不同的，只要求在函数层面证明等价，另外写一段文字说明形状之间如何对应。不需要重做任何 kernel 证明，也不准改任何包。
4. **差分测试**：规范函数对真实指令做差分测试。x86 用本机 gcc，NEON 用 qemu-aarch64，RVV 用 qemu-riscv64 在 VLEN 128/256/512 下，HVX 用 qemu-hexagon。用例取各包用例的并集，再加专门构造的特殊值：各类 NaN（含 payload、signaling）、±Inf、±0、非规格数、最大/最小有限值、整数边界。记录用例数和结果。
5. **报告** `REPORT.md`：
   - 不一致清单，按严重程度排序。**最严重的一类是：某个已批准包的合同在某个输入上与真实硬件不符**。这意味着该包的证明是相对于一个不忠实的合同做的。逐条写清楚包、函数、输入、硬件结果、合同结果，以及这个输入在该 kernel 的前置条件（spec.c）下能否到达。
   - 统计：多少函数可以直接证明等价，多少只是命名或形状不同，多少有语义差异。
   - 一个检查脚本：重新编译规范库，跑差分测试，跑全部交叉核对引理。用法照 check.py 的惯例：`--jobs 32 --run-dir <空目录>`，在 status.json 里记录完整命令行，rc=0 才算通过。

## 规则
- 只在自己的 `work/` 里写文件。各包、规则工具和仓库其他文件一律只读。不提交。
- 不加新公理。Print Assumptions 的结果只能出现 STANDARD 白名单里的公理（`../assumptions-allowlist.STANDARD.txt`）。禁止使用 `addr_of_arrow_field_inv`。
- 发现某个已批准包的合同不忠实时，**不要去改那个包**，写进报告，由监督者决定。
- worker 单次工具调用最长 2 小时。长任务要拆开跑，后台任务显式给足时限。超过 2 小时的完整运行写清楚命令，交给监督者来跑。
- 并行用 `--jobs 32`。每个 coqc 要有 timeout，内存不超过 32 GiB。
- 先做盘点和不一致清单，这一步就是交付的第一阶段。规范库的设计（统一表示和内存形状）做完后，先写一份设计说明停下，交监督者审，审完再大规模写合同。
