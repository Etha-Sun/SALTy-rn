# 统一 intrinsic 库：监督者裁定（2026-11-09 23:20Z，三个 ISA 通用）
这些裁定起因于 W31 的 DESIGN.md（⚑1–⚑8），W30 和 W32 也必须照此执行，保证三个 ISA 的约定一致。
1. **寄存器 cell：** 用与 lane 同宽的无符号类型，值就是比特模式（例如 `unsigned char s[16]`）。合同里不做有符号与无符号的换算，整数的有符号解释交给具名 Coq 函数处理。（⚑1）
2. **内存形状：** 载入用一般形式 base+偏移（`p == base + idx*sizeof(T)`，`0<=idx`，`idx+N<=n`）；存出用"至少 N 个"的 undef 前缀形式。"恰好 N 个"只是其中的特例。（⚑2）
3. **可交换的二元浮点运算：** C 层合同写成紧的两值关系（`exists R`，R 取两种操作数顺序的结果之一）。原因是编译器会交换操作数，这一点已经实测（clang 下两个 NaN 相乘）。指令层另给确定性的函数。（⚑3）
4. **融合乘加：** 两次舍入的版本（`vmlaq`/`vmlsq`，x86 的 mul+add）保留，并把前提 `-ffp-contract=off` 写进 ledger，由门禁检查编译命令行。融合版本（`vfmaq`、FMA3）单独给合同。（⚑4）
5. **D 寄存器和其他窄寄存器：** 用 lane 列表表示，与 Q 寄存器一致。打包成 u64 的写法只作为视图引理。（⚑5）
6. **ISA 无关的 C 辅助函数**（例如 `unaligned_store_u16/u32`）：不进任何 ISA 的 intrinsic 库，另设一个"通用辅助"库，暂由 W30 收录。它们有 C 函数体，所以按门禁最低要求第 6 条处理，差分测试必须执行原函数体。（⚑6）
7. **首版范围：** 只做已批准包里用到的 intrinsic，再加上 E3 在做的几对（W19、W25、W26）会用到的。不额外扩展。（⚑7）
8. **shim 头和规则工具的配置：** 库里提供类型定义草案，真正落到 shim 和工具配置，由监督者另外安排。（⚑8）
9. **NaN：** 一律按 ISA 手册的伪代码写，不使用 QCP `fp32_*` 给出的 NaN 结果。W31 发现 QCP 的 `fp32_mul` 对任何 NaN 结果都返回 `0x7F800001`，硬件从不产生这个值。差分测试必须做**比特级**比较，不能只比"都是 NaN"。容差只能写成关系式里明确的分支。

## 补充（23:30Z，W32 的 D1–D8，RVV/HVX）
10. **store 用 undef 形式（D1）**：Require `undef_full(p, vl)`，Ensure `full(p, vl, …)`。vl 之外的内存不出现在合同里，由 frame 规则保持不变。这与 RVV 的 tail/mask 不写内存的语义一致。库要附一条引理 `full ⊢ undef_full`，这样"覆盖已有值"的用法（W07、W08 的 full → full）可以导出。
11. **浮点 lane 一律用 Z 位模式（D2）**，不再使用 `FVec::full(list fp32)`。掩码 lane 用 `unsigned char`，取值 0 或 1（D3）。类型定义（typedef）由库统一提供，各包只 include（D4）。
12. **库只给通用合同（D5）**。`vl == 1` 时的单元素形状，通过转换引理从通用合同导出。
13. **`_tu` 的别名限制版保留（D6）**，命名成"原地累加"模式，写明适用条件。不带别名限制的一般版本，等真有 kernel 用到再加。
14. **vsetvl（D7）：规范形式采用"确定性，按函数参数化"**，即沿用 W14 的做法：合同的结果等于某个满足 `vsetvl_rel` 的函数 `vf(AVL)`。依据是 RVV 1.0 规定 vl 只取决于 AVL 和 vtype。`vf` 必须是**被全称量化的参数**，不能写成 Coq 的 `Parameter`/`Axiom`，Print Assumptions 里不得出现它。纯关系式版本作为推论导出。
15. **掩码按"每个元素一个 lane"建模（D8）**，保留这个做法。将来遇到按位处理掩码的 kernel，再补 lane 与位之间的映射。

## 补充（23:50Z，W30 的 D1–D5，x86）
16. **NaN 关系式的范围（x86 D1）**：`add`、`mul`（128 位和 256 位）以及 `fmadd`/`fmsub`/`fnmadd` 用关系式，因为编译器会交换操作数或改变融合方式，实测结果不唯一。`sub`、`div`、`sqrt`、`max`、`min` 按 SDM 写成确定性合同，并在差分测试里持续逐比特核对。与第 3 条一致。
17. **按元素类型分变体（D3）**：接受。同一个内存 intrinsic 读不同元素类型时，用按元素类型命名的合同变体。
18. **W13、W19、W25、W26 用到的 13 个名字纳入第二阶段（D4）。**
19. **Hsz（D5）**：第二阶段实测 QCP 能不能直接算出统一结构体形式下的 sizeof。如果能，新包不再引用 Hsz。已批准的 W12 维持不变。
20. **已批准包的 NaN 比特不忠实问题（D2）**：交用户决定（PENDING-USER P-NaN-bits）。在用户决定之前，各 worker 先做**整核端到端 NaN 差分**：在真实硬件或 QEMU 上跑原版 kernel，同时在包里的 Coq 模型（或忠实翻译它的 C 参考实现）上算同一个输入；输入要富含 NaN，或者在计算中会产生 NaN（例如 0×Inf、Inf−Inf）；按该包 spec 的观察关系比较最终输出。分工：W30 负责 W02、W09、W27；W32 负责 W07、W08、W10、W22。另外要逐包读代码，标出 kernel 里所有会"读 NaN 比特"的操作：reinterpret、按位运算、按符号位做 blend 或选择、浮点转整数。

## 更新（2026-11-10）：用户决定 P-NaN-bits 先记录、暂不处理
第 20 条里的"整核端到端 NaN 差分"**暂停，不再做**。已经做出来的结果保留，写进 REPORT，但不要扩大范围。保留的工作有两项：不一致清单（A 类），以及读代码标出"读 NaN 比特的操作"（这项便宜，有助于以后处理）。第二阶段的重点回到规范库、交叉核对引理和逐比特差分测试。

## 补充（2026-11-11，v1.1）
21. **RVV 元组类型**（例如 `vfloat32m1x6_t`）用平铺数组 `unsigned int s[k*N]` 表示：先放分量 0 的 N 个 cell，再放分量 1，依此类推。`vlseg` 类指令每个分量的尾部 lane 都不可知，统一写成一个 `exists T`。这是 W32 的设计，监督者接受。
22. **版本：** v1.1 = NEON v1.1（119 个 intrinsic）+ RVV v1.1（135 条合同）+ HVX v1 + x86 v1 + common v1。各包的 ledger 要钉住本目录的 `SHA256SUMS`。
23. **v1.2**：v1.1 的基础上加 RVV 的 NaN 检测与选择（`vmfne`、`vmfeq`、`vmerge`、`vfmerge`，覆盖所有 LMUL），用于 NaN 传播的修复变体。`vmfne` 和 `vmfeq` 只给自比较形式 `vmfne(v,v)`，合同要求 `qcp_a0 == qcp_a1`，与 `_tu` 合同同一做法；两个不同寄存器的比较目前没有合同。
24. **v1.3**：在 v1.2 的基础上加 RVV m8 的 reinterpret（两个方向）和 `vle32_v_u32m8`（c05 maxpool 的 NaN 修复要用）。
25. **v1.4**：NEON 的 `vld1q_f32` 和 `vld1q_u32` 推广为允许读"前缀已定义、后缀未定义"的窗口，未定义 lane 取任意值，与 R47 是同类建模假设，见 DESIGN 第 11、12 节。使用这两个合同的包必须 include `neon/strategies/neon_array.strategies`，并把 `neon_array_strategy_proof.v` 一起编译。旧形态是特例，向后兼容引理已证。
26. **v1.5**：NEON 的 `vld1q_f32` 和 `vld1q_u32` 再推广为按 cell 写成 option 的窗口（`mixed_full`），中间可以有洞；v1.4 的形式和全部已定义的形式都是特例。任意形状的洞，调用者用 `full_to_mixed_full`、`undef_full_to_mixed_full`、`mixed_full_merge_to_mixed_full` 拼出 `mixed_full`。编译策略时要加 `-Q <NeonLib 目录> NeonLib`。见 DESIGN 第 13 节。
