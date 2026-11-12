# Bug 记录

验证过程中发现、能追溯到具体来源的 bug，按来源分文件夹存放：

| 文件夹 | 收录范围 |
|---|---|
| [xnnpack/](xnnpack/) | XNNPACK 自身的问题：kernel 与 XNNPACK 自己的参考语义不一致，或 API、参数初始化漏检等。E1 原始 NEON A 的问题也放在这里，因为 A 来自 XNNPACK |
| [bopt/](bopt/) | 最终优化 RVV kernel（Bopt，`keaganchern/optimized-rvv-kernels@80feb4564`）自身的问题 |
| [qcp/](qcp/) | QCP 验证工具（前端、符号执行）的缺陷 |
| [divergences/](divergences/) | 已确认 A ≠ B，但按 XNNPACK 契约不算 bug：维护者声明不保证（如 NaN 的 min/max），或差异落在 XNNPACK 允许的容差内。照样附反例和 L1 分析，供观察关系和 spec 决策使用 |

## 每条记录必须写明

1. **发现途径：** 在哪个实验（E1/E2/E3/E4）中，验证哪一对程序时发现；是证明失败得到的反例，还是辅助手段（普查、SMT 有界证伪、差分测试）先给出线索、再经验证确认。
2. **固定版本**、触发条件和最小反例。
3. **证据：** 源码位置、运行结果（真实 intrinsic + QEMU 或硬件）。
4. **能否在原始应用中出现**：按 `research/project-plan-20261102/LESSONS.zh-CN.md` L1 的流程，逐步查 XNNPACK 的调用路径。
5. **偏离方：** 对照 XNNPACK 参考语义，说明哪一侧不一致。
6. **修复计划**（必填）：
   - 最小补丁和存放位置；原件保留；
   - 修复后要验证的结论，例如 A_fixed ≡ Bopt 或 A ≡ Bopt_fixed；
   - 性能影响：修改 Bopt 时必须实测，不能只写"预计不影响"；
   - 是否需要向上游报告，以及对外报告需要用户同意这一点。
7. **对实验结论的影响：** 原始结论（例如"原始 A ≠ Bopt"）始终保留，修复后的结论单独报告。
8. **状态。**

推断与已验证的结论分开写。

## 索引

| 编号 | 发现途径 | 标题 | 状态 |
|---|---|---|---|
| [XNN-001](xnnpack/XNN-001-vclamp-tail-order/README.zh-CN.md) | E1 s8-vclamp（A ⇔ Bopt），证明时得到反例 | s8/u8 vclamp 的 SIMD 实现中，尾部 min/max 顺序与参考语义相反，`min > max` 时结果不一致 | 已确认；W4 已证明 s8 的 A_fixed ≡ Bopt（VLEN 512/128/256），监督者复检中；u8 待 BOPT-001 |
| [XNN-003](xnnpack/XNN-003-s8u8-rminmax-rvv-tail-agnostic/README.zh-CN.md) | E3-33 s8-rmax（XNNPACK NEON ⇔ XNNPACK RVV），证明时得到反例 | **一族（11-07 扩大）**：RVV 循环累加器用 tail-agnostic op 更新（无 `_tu`），尾部 lane（含已累计值）可被写成全 1，再按 vlmax 归约。8 个模板、26 个生成文件、15 个注册项：s8/u8/f16 rminmax，f32/f16-f32acc/qs8/qu8 rsum | 已确认（W04、W11 QEMU `rvv_ta_all_1s=true` 复现，监督者读源码核对）；E3-33 修复版 V-006 ≡ NEON 已证明并批准；修复提案 `_tu`；未对外报告 |
| [XNN-004](xnnpack/XNN-004-s8-hvx-reduce-float-ub/README.zh-CN.md) | E2/E3 HVX s8-rmax（W03），读源码 + UBSan 实测 | `xnn_reduce_max_s8`/`min_s8` 返回 float（来自无符号 lane），赋给 int8_t 时负值越界转换为 UB；当前编译结果碰巧正确 | 修复变体 V-007（返回 int8_t）；未对外报告 |
> **用户 2026-11-09 裁定（P-NaN）：** XNN-005 到 XNN-008 合并计为**一类错误**："XNNPACK 没有规定 NaN 行为，同一算子在不同 ISA 上的 NaN 行为不一致"。XNN-006（vlog 把 NaN 和 +Inf 都算成约 88.78）单列为这一类中更强的子项。有简单修复的就给出修复：vexp 交换钳位操作数；gemm/dwconv/vmulcaddc 的 sse 和 scalar 版改为常量在前。没有简单修复的（归约）在条件 C-017（输入无 NaN）下证明，并写明结论缩小。均未对外报告。

| [XNN-005](xnnpack/XNN-005-f32-vexp-nan-clamp/README.zh-CN.md)（候选；一类错误，见上） | E3-03 f32-vexp（NEON ⇔ FMA3，W19）2^32 穷举 + Coq lane 定理 | rational-3-2 模板的指数钳位 `min(max(x,lo),hi)` 在 x86/scalar 上把 NaN 变成有限值，exp(NaN) 输出 +0.0；NEON/wasm 输出 NaN。NaN 契约未定（测试只覆盖 [-10,10]，scalar 同样返回 0） | 候选；兄弟排查 W23 进行中；未对外报告 |
| [XNN-006](xnnpack/XNN-006-f32-vlog-nan-exponent/README.zh-CN.md)（候选） | W23 兄弟排查，实测 | f32-vlog 用整数位运算取指数，NaN 和 +Inf 都输出约 88.78（avx512f 除外） | 候选；交用户（P-NaN）；未对外报告 |
| [XNN-007](xnnpack/XNN-007-f32-rminmax-x86-scalar-nan-dropped/README.zh-CN.md)（候选） | W23 实测；E3-09/E3-10 反例 | x86 和 scalar 版的 f32 rmax/rmin/rminmax 依位置静默丢弃 NaN；NEON 保留 | 候选；交用户（P-NaN）；未对外报告 |
| [XNN-008](xnnpack/XNN-008-f32-minmax-sse-scalar-nan-to-bound/README.zh-CN.md)（候选） | W23 实测 | gemm/igemm/dwconv/vmulcaddc 的 sse 和 scalar minmax 把 NaN 变成钳位上下界（relu6 下得到 6.0 或 0） | 候选；交用户（P-NaN）；未对外报告 |
| [BOPT-001](bopt/BOPT-001-u8-vclamp-params-abi.zh-CN.md) | E1 准备阶段：改写工具的差分测试暴露了编译冲突，再审源码发现 | u8-vclamp 自定义的 params 布局（uint8）与 XNNPACK（uint32）不一致 | **已实测确认**（W14）：`x=1, min=0, max=1` 时 Bopt 输出 0，A 输出 1；Bopt_fixed 已在 QEMU 上通过，证明进行中 |
| [QCP-001](qcp/QCP-001-float-array-field.zh-CN.md) | E1 f32-vadd，RVV shim 生成 VC 时 | 局部 struct 中的 float/double 数组字段无法通过类型推断 | 已复现；E1 用比特 lane 表示绕开；未向作者报告 |
| [QCP-002](qcp/QCP-002-struct-array-assign.zh-CN.md) | E1 s8-vclamp，证明拷贝适配器时 | 数组字段 struct 之间的整体赋值无法符号执行 | 已复现；shim 拷贝改用逐 lane 循环 |
| [BOPT-002](bopt/BOPT-002-f32-f16-vcvt-nan-to-inf.zh-CN.md) | E1 f32-f16-vcvt：harness 差分给出线索，W12 用真实参数确认 | Bopt 去掉了 NaN 分支，qNaN 被转成 Inf（0x7c00；A 和参考为 0x7e00） | 已确认；修复计划见记录，未实施 |
| [BOPT-003](bopt/BOPT-003-qu8-vadd-narrow-saturation.zh-CN.md) | E1 qu8-vadd-minmax：harness 差分给出线索，W12 用 XNNPACK 真实 init 确认 | Bopt 先做不饱和的有符号截窄，再做无符号饱和，负值变成 255 | 已确认；修复计划见记录，未实施 |
| [DIV-001](divergences/DIV-001-f32-vmax-nan.zh-CN.md) | E1 f32-vmax：旧反例重放，W11 | 单侧 NaN：A 输出 NaN，Bopt 输出另一个数 | 不等价已确认；维护者声明不保证；语义目标待用户决定 |
| [DIV-002](divergences/DIV-002-f32-vmin-nan.zh-CN.md) | E1 f32-vmin：同上 | 同上 | 同上 |
| [DIV-003](divergences/DIV-003-qs8-vmul-rounding.zh-CN.md) | E1 qs8-vmul-minmax-fp32：W12 分诊 | 舍入策略不同，差 1，在 XNNPACK tester 的 ±1 容差内 | 不等价已确认；严格比较还是带容差比较，待用户决定 |
| [QCP-003](qcp/QCP-003-do-while-ull-decrement.zh-CN.md) | E1 qu8-rsum（W9），生成 VC 时 | do-while 中 `unsigned long long` 的 `--n;` 导致前端异常；条件表达式中的 `--`、内联 asm 也无法解析 | 已用工具 v1.2（R14–R16）绕开 |
| [BOPT-004](bopt/BOPT-004-qs8-vlrelu-multiplier-narrowing.zh-CN.md) | E1 qs8-vlrelu：W23 用真实 init 参数复现 | 乘数 +32768 被截窄成 -32768，正负分支的乘法方向都错 | 已确认；修复待排期（受 Codex 额度限制） |
| [BOPT-005](bopt/BOPT-005-qs8-vcvt-multiplier-and-saturation.zh-CN.md) | E1 qs8-vcvt：W23 | 乘数预移位后截断成 -32768；另外先截到 8 位再加输出零点，丢掉了本可被零点抵消的值 | 已确认；修复待排期 |
| [XNN-002](xnnpack/XNN-002-qu8-rdsum-rows/README.zh-CN.md) | E1 qu8-rdsum（W21）：QEMU 差分 + L1 调用路径追查 | XNNPACK 的 qu8-rdsum NEON kernel 把 rows 截断成 int；经 reduce 算子可传入 rows ≥ 2^31，此时跳过全部计算（A 与 XNNPACK 源码逐字节相同） | **新发现，已确认**；A_fixed（3 行改为 size_t）已在 QEMU 上通过；QCP 证明被 QCP-004 阻塞 |
| [QCP-004](qcp/QCP-004-neon-target-crash.zh-CN.md) | E1 x32transpose、qu8-rdsum（W21） | 生成 NEON 侧 VC 时 QCP 崩溃（SIGSEGV）；另有不可达分支中 record 初始化报错的最小例 | 根因未定位；搁置 |
| [QCP-B1](qcp/QCP-B1-byvalue-struct-where-require-not-consumed.zh-CN.md) | E2/E3：W04、W13 先发现，W18 刻画并审计全部包 | **可靠性**：按值结构体实参加 `where v=&x` 时，被调函数的 Require 原子在调用后没有被消耗，VC 左端同一地址出现重复的 `\|->`（或 `\|->` 与 `\|->_` 并存），导致空真；已在复现中证出错误的后条件 | 已批准的包经扫描不受影响；X-C 出参形式（v1.10/v1.12）绕开，交包前用 `scan_goal.py` 门禁；未向作者报告 |
| [QCP-B2](qcp/QCP-B2-addr_of_arrow_field_inv-inconsistent.zh-CN.md) | E2/E3：监督者审计公理时发现 | **可靠性**：QCP 的 `addr_of_arrow_field_inv` 与 `eval_addr`、同余公理一起可推出 False（`rechecks/axiom-consistency/Inconsistency.v` 机器证明） | 列为禁用公理，门禁检查它不出现；未向 QCP 作者报告 |
| [QCP-005](qcp/QCP-005-bare-for-condition-32bit-truncation.zh-CN.md) | E3 f32-rmax（W14），W05 复测 | `for (; a; )` 中 `size_t`/指针类型的裸条件被翻译成 `signed_last_nbits a 32 <> 0`（按 32 位截断）；`while (a)` 不受影响。可能漏掉真实路径 | 规则工具 R36（v1.12.1）绕开；未向作者报告 |
| [QCP-006](qcp/QCP-006-do-while-inner-for-if-segfault.zh-CN.md) | E2 f32-ibilinear（W08）、E3 x32-transposec（W26） | 外层 do-while 内是带 Inv 的 for、for 后紧跟 `if` 时段错误（rc=139）；可能与 QCP-004 同源 | 根因未定位；`bh = bh;` 自赋值补丁待签字；未向作者报告 |
| [QCP-007](qcp/QCP-007-assert-omits-live-locals-segfault.zh-CN.md) | E3 qs8-vadd（W25），二分探针 | 中途 Assert 漏列仍存活的局部变量时段错误，而不是报告蕴含不可证 | 写出全部局部变量（`undef_data_at`）即可通过；无最小例；未向作者报告 |
| [QCP-008](qcp/QCP-008-void-ptr-arith-annotation-printer-crash.zh-CN.md) | E3 x32-transposec（W26） | 注解中对 `void*` 做指针算术时，VC 打印器报 `unsupported sizeof type 0` 退出 | 用幽灵字节地址绕开；未向作者报告 |
| [QCP-009](qcp/QCP-009-float-literal-trailing-dot-coq-lexer.zh-CN.md) | E3 f32-vcopysign（W15） | `0.f`、`-0.f` 被打印成 `(0.)`，Coq 词法器拒绝；符号没有丢失 | 规则工具 R43（v1.14）绕开；未向作者报告 |
| [QCP-010](qcp/QCP-010-local-float-array-initializer.zh-CN.md) | E2 f32-velu AVX2（W09） | 函数内的 float/double 数组不被接受（`Unsupported array initializer element type`）；`XNN_ALIGN` 和结尾逗号的说法缺日志 | 规则工具 R45（v1.14）绕开；未向作者报告 |
| [QCP-011](qcp/QCP-011-pointer-param-type-mismatch-fatal.zh-CN.md) | E2 f32-velu AVX2（W09） | 原型形参 `const __m256i_u *` 与调用处实参 `(const __m256i *)` 不同，致命错误（QCP 原始报错证据未找到） | 合同库改用 `const __m256i *`；未向作者报告 |
| [QCP-012](qcp/QCP-012-pure-disjunction-in-annotations.zh-CN.md) | E3 x32-transposec（W26），另有 W02/W06/W10 的记录 | 注解中的纯 `\|\|`：Assert/Inv 报 “every entailment post branch … inconsistent”；Require 中的析取只取第一支 | 改写成 Coq 函数的等式或幽灵变量；未向作者报告 |
| [QCP-013](qcp/QCP-013-strategy-rule-breaks-symexec.zh-CN.md) | E2 qs8-vprelu（W07） | 加入一条健全的策略规则（21，字节数组拆分）后，`compare_outputs` 符号执行报返回义务不一致 | bridge 改用不含规则 21 的策略集；根因未定位；未向作者报告 |
| [QCP-014](qcp/QCP-014-uninitialised-vector-local-read.zh-CN.md) | E3 x32-transposec（W26 G-T6） | 读取未初始化的向量局部变量时，调用前置条件无法满足（建模限制，不一定是缺陷） | 规则工具 R47（v1.15，建模假设）；未向作者报告 |
| [QCP-015](qcp/QCP-015-usability-integer-pointer-modelling.zh-CN.md) | E2/E3 多个 worker | 可用性合并条目：注解中的指针偏移按元素缩放、无符号量没有 `0 <=`、名字捕获、`lia` 与 div/mod | 包内或证明层绕法；未向作者报告 |
| [QCP-016](qcp/QCP-016-performance-large-states.zh-CN.md) | E2/E3：W13、W06、W10、W25 等 | 性能合并条目：`sep_apply` 的预合一、`vc_auto`、`infer()` 策略配对、整核 QCP 时长、coqc 内存 | `fsep_apply`、`vc_auto_x`、语法匹配策略、分片；未向作者报告 |
