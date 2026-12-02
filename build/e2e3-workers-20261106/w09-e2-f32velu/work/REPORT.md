# W09 报告：E2 f32-velu（AVX2 → RVV）

## 结论
**完成（待监督者复检）。** 用仓库规则工具 v1.14.0 的原样输出（含 R45：函数内 `static const float` 表 → 文件作用域），从空目录运行 `python3 proof/check.py --jobs 32 --run-dir run-final7`，**rc = 0**，`status.json` 里 `passed: true`，18 个门禁全部为真；405 个子步骤（QCP、coqc、差分、`Print Assumptions`、见证、原版反例复现）没有一个非零退出。
证明的是：在 `spec.c` 的前置条件下（`[VEKTO-C-候选]` beta 有限且非零 = C-009；`[VEKTO-C-018]` 输入输出两两不重叠，不覆盖原地调用），AVX2 kernel 与 RVV kernel（VLEN 128/256/512）输出逐位相等或同为 NaN。**原版在 beta ∈ {0, ±Inf, NaN} 时不等价的结论保留**，并由门禁在原版源上（C/QEMU 级）实际复现。

## 最终命令、退出码、运行目录
- 命令（工作目录 `work/`，没有 `--update*` 一类开关，也没有 `--rvv-only`；`status.json` 的 `command_line` 记了完整命令行）：
  `timeout 7000 python3 proof/check.py --jobs 32 --run-dir /srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w09-e2-f32velu/work/run-final7`
- 退出码 **0**。运行目录 `run-final7/`（保留，供复检），日志 `logs/check-final-7.log`，状态 `run-final7/status.json`。
- 规则工具：仓库 `tools/rvv_ptr_lower` v1.14.0，`rvv_ptr_lower.py` sha256 `6c77a19e228a2aa81c48b4f7a8b389049a0a22391b25d9390ef63ff90e5fedd3`（与监督者 TOOLS-114-READY 一致），在 `ledger.json` 中钉住；门禁 `tool_pin_and_lowering` 重新用该工具生成两侧输出并与 `proof/lowered/{rvv,x86}` 逐字节比对。
- 门禁（`status.json.gates`）：identity、tool_pin_and_lowering、contract_library_audit_rvv、x86_contract_library_audit、qcp_goal_generation、call_closure_rvv、call_closure_x86、strategy_goals_match_committed、**kernel_contract_equality**（新）、coq_compile、difftest_rvv、difftest_x86、**original_non_equivalence_reproduced**（新）、x86_contract_library、x86_table_initializer、x86_kernel_proof、print_assumptions、nonemptiness_witness。
- 耗时（本次）：QCP x86 整核约 25 分钟（RVV 三个核各约 80 s），Coq 编译约 60 分钟，差分约 35 分钟，其余是 `Print Assumptions`、见证、反例复现；整次不超过 1 小时 52 分钟（02:12 开始，我在 04:04 确认已结束）。

## 按监督者要求的逐项核对
- **R45 / 仓库工具输出**：`proof/lowered/x86` 现在是 v1.14 的原样输出（294 处改写，含 R45，0 拒绝）。表被改成 `static const float qcp_xnn_f32_velu_ukernel__avx2_rr1_lut4_p4_perm_u32_table[8] = {...}`（十进制字面量，值等于原版十六进制浮点字面量）。我把 spec.c、bridge.c、`gen_units_x86.py`、witness 门禁、wrapper 注释里的 `qcp_table` 统一改为这个工具生成的名字；`check.py` 的 `--x86-normalized-override`（开发替身 `r33_standin.py`）已整体删除。`table_init_lemma` 照旧在门禁里证明 8 个字面量等于 `xt_table`。
- **禁用公理**：`Print Assumptions`（940 个义务，RVV + AVX2 + 桥接）的公理集合为 STANDARD 白名单加 `SeparationLogic.Snaive_C_Rules64.addr_of_arrow_field`（用户 11-09 已批准）。白名单里没有 `addr_of_arrow_field_inv`，`status.json.assumptions.axioms_used` 里也没有。包内白名单与 STANDARD 一致（"待批准"标注已删除）。
- **门禁最低要求六条**：
  1. 合同相等：新增 `gates.check_kernel_contract_equal`，从预处理后的证明单元（RVV 三个 VLEN 各一个、AVX2 一个）与消费方（`wrapper.c`，spec 调用 kernel 的单元）里各抽出 `void NAME(签名) /*@ 合同 */` 整段，去掉空白后要求**完全相等**（含函数名、签名）。比较长度：RVV 724 字符 ×3，x86 840 字符。旧的"子串"检查已删除。
  2. 差分测试在 `check.py` 里真的重跑（`difftest-build`、`difftest-rvv128/256/512`、`difftest-x86`），每次重新生成 Coq 数据并在 Coq 里核对 vsetvl 对；不比对旧输出的哈希。
  3. 原版不等价：新增 `cex/cex.c`、`cex/run_cex.py`，门禁在**原版源**（`impl/` 的 AVX2 源用 gcc -mavx2 -mfma 原生运行；`impl/` 的 RVV 目标用 zig clang 编译，QEMU 7.2 与 11.1.3，VLEN 128/256/512 共 6 种）上跑 80 个 (beta, x) 用例。断言：beta 有限非零 → 0 不一致；beta ∈ {±0, ±Inf, NaN} → 每种配置 13 个不一致；记录的反例 x = -Inf, beta = +0：A = `0xBF800000`，B = `0x7FC00000` 在 6 种配置下都复现（见 `status.json.original_non_equivalence`）。
  4. 命令行写入 `status.json.command_line`；没有 `--update*`。
  5. 工具用仓库批准版本并钉 sha256（上）。RVV 一侧使用 `proof/tool-config-r21.json` = 仓库 v1.14 `config.json` 加 `isa.rvv.enable_r21 = true`（sha 在 ledger；与之前相同的做法，建议 R21 成为 RVV 默认）。
  6. 本包没有"有 C 函数体的辅助函数当合同用"的情形（RVV 的 `qcp_p_*`/`qcpo_*` 是 intrinsic 合同；AVX2 的 `qcpo_*` 同样）。
- **B1 扫描**：`python3 ../../w18-qcp-byvalue-audit/work/tools/scan_goal.py run-final7/build > logs/scan_goal-final7.log`。结果：16 个 goal 文件，1235 个 VC，15446 个 LHS 点对点原子，**0 个 VC 在同一地址出现重复**（`logs/scan_goal-final7.log`）。写堆的被调函数都是指针形参（工具的 X-C 形式）。
- **NOTICE-PNAN（NaN 处理）**：观察关系是"逐位相等，或两边都是 NaN"。本对的 NaN 来源是参数 beta：`x·beta` 在 beta ∈ {0, ±Inf, NaN} 时对非 NaN 的 x 产生 NaN，最后的选择看这个乘积的**符号位**（x86 `blendv` 看 `vx·beta` 的符号，RVV 看整数视图的符号），x86 默认 NaN 是负的 `0xFFC00000`（或沿用 beta 的 NaN 符号），RISC-V 是正的规范 NaN。**"有没有简单修复"的判断：没有。** 任何修复都必须改变两侧之一的选择语义（例如改成按 x 的符号选，但 XNNPACK 刻意对 `x·beta` 做选择，beta < 0 时语义不同），或在两侧加显式 NaN 规范化；这不是交换操作数顺序这类局部修改。因此保留用户 11-07 已确认的条件 C-009（beta 有限且非零；XNNPACK `xnn_init_f32_elu_scalar_params` 恒设 beta = 1.0f，不可达），结论比原规格窄，原版 A≢B 与反例是主结果。输入 x 为 NaN 时两侧输出都是 NaN，在观察关系下相关，不需要 C-017。若监督者希望把 C-009 并到 C-017 的 NaN 族，请指示，`spec.c` 只改注释标记。
- **NOTICE-C018（原地调用）**：`spec.c` 里新增 `[VEKTO-C-018]` 注释：输入与两个输出缓冲区两两不重叠（Require 里的分离合取），不覆盖原地调用；理由写明是建模限制而非 XNNPACK 前提。结论里已声明"不覆盖原地调用"。velu 在 NOTICE 的适用列表里（E2 的 vsigmoid、velu、x8-lut、qs8-vprelu）。

## 包结构（v2）
- `impl/`：两个原版源（sha256 在 `ledger.json`；AVX2 原件与 `benchmark/XNNPACK` 的 `src/f32-velu/gen/f32-velu-avx2-rr1-lut4-p4-perm-u32.c` 逐字节相同，sha256 `70a7140b…`）。RVV 目标 `impl/src/f32-velu/gen/f32-velu-rvv-rr1-lut4-p4-perm-u2v.c` 是为本任务生成的冻结目标。
- `spec.c`（只含 `equivalent`；`[VEKTO-C-候选]`（C-009）、`[VEKTO-C-018]`、`[VEKTO-X86-表]` 注释）、`spec/observation.v`、`proof/bridge/`（桥接合同、比较器、`EluSpec`）、`proof/lowered/{rvv,x86}/`（工具 v1.14.0 输出）、`proof/check.py`、`ledger.json`、`cex/`（原版反例复现）。
- 证明层（不触碰 C）：`proof/lib/gen_units*.py`（给工具输出加 QCP 注释：前端、合同、循环不变式、`where`）、`proof/lib/gen_body*.py`（统一脚本 + 手写证明装配）、`x86/proof/hand/*.v`（15 个 entail/return 手写证明）、`x86/proof/*.v`（`EluMask`、`EluTail`、`EluMerge`、`EluRet`、`EluLoop`、`FloatSplit` 等引理）、`x86/contracts/avx2/`（AVX2 合同库）、`contracts/rvv/`（RVV 合同库）。

## 观察关系与反例（L1）
- 观察关系：逐位相等，或两边都是 NaN（`spec/observation.v`）。
- 反例：见上"NOTICE-PNAN"一条；x = -Inf, beta = 0：A = 0xBF800000，B = 0x7FC00000（目标生成阶段 1771 个不一致元素在 `logs/suite_final.log`；本次门禁在原版源上重新复现）。**原始结论"A ≠ B"保留。**
- 条件 C-009：beta 有限且非零。依据：XNNPACK 恒设 beta = 1.0f（`src/microparams-init.c:640-649`）；经验上是最弱边界（beta 有限非零时全部测试 0 不一致，包括 2^32 穷举 prescale = beta = 1，alpha = 1 与 0.7，VLEN 128/256/512，QEMU 7.2 与 11.1.3）。prescale 与 alpha 不影响控制流。
- 条件 C-018：不覆盖原地调用。

## 需要监督者留意（先给推荐）
1. **`__m256i_u`**：工具 v1.14 的 `qcp_x86_ptr_ops.proto.h` 仍把 `qcpo__mm256_loadu_si256` 的形参写成 `const __m256i_u *`，调用处是 `(const __m256i*)`；QCP 把指针类型不同视为致命错误，所以合同库用 `const __m256i *`，`gates.audit_x86_contract_library` 只容忍这一个别名（`__m256i_u` 是 `__m256i` 的无对齐、may_alias 写法）。推荐：让工具把原型与调用处的类型对齐；在此之前这条审计放宽请监督者确认。
2. **x86 表的名字与 `static`**：工具把表改名成 `qcp_<函数名>_table` 且保留 `static`；bridge/spec 里以同名的非 static 声明引用它（两个单元分开证明，合同里只有 `FloatArray::full(&(table),8,xt_table)` 一个只读资源）。QCP 单元内符号执行通过，门禁核对 8 个初始化字面量等于 `xt_table`。
3. **证明层生成器的地位**：`gen_units_x86.py`（给工具输出加注释，不改 C token；从工具输出读取 R45 表并在读不到时标记 Blocked）和 `gen_body_x86.py` 属于证明层，请监督者确认这类脚本允许（与 W02 的锚点补丁生成器同类）。
4. **预算**：整包 `check.py` 不超过 1 小时 52 分钟（机器负载下）。x86 QCP 整核约 25 分钟，单个 coqc 都在 1800 s 以内。

## 修改清单与理由
- **规则工具输出**：`proof/lowered/rvv`（30 处，0 拒绝；配置 `proof/tool-config-r21.json`）；`proof/lowered/x86`（294 处，含 R45，0 拒绝；仓库默认配置）。RVV 一侧与上轮 v1.12.1 输出相比只有版本串不同；x86 一侧与 v1.12.1 相比的差异正是 R45 的表提升。**没有任何手改的 C，没有包内私有的改写脚本。**
- **新增条件**：只有 C-009（beta，已由用户 11-07 确认）；C-018 是用户 11-09 的建模限制。
- **新增/修改的门禁**：`kernel_contract_equality`（严格相等，替换旧的子串检查）、`original_non_equivalence_reproduced`（`cex/`）、`status.json.command_line`；删除 `--x86-normalized-override`；witness 的 `axioms` 改为 `sorted(...)`。
- **共享合同库**：RVV 与 AVX2 各一个，路径与 sha256 在 `ledger.json`；合同写成函数式（具名 Lanes 函数作用于输入 lane，资源前后对应；没有 `False`、没有存在量词，RVV 的尾部 lane 例外为任意值）。差分：RVV 对 QEMU 7.2 与 11.1.3（VLEN 128/256/512 各 11000 例，22 个函数，vsetvl 对在 Coq 里证明），AVX2 对本机真实指令（gcc -mavx2 -mfma，11000 例，22 个 xv 函数）。AVX2 差分里 sub/mul/fmadd/fmsub 有若干 lane 是"两边都是 NaN 但载荷不同"，按观察关系处理，没有当作不一致。
- `ModelUnf.v`、`FloatSplit.v`、`gen_body_x86.py` 的 `ent`/`landcase`、15 个手写证明：同前（AVX2 整核证明的支撑；没有 `Admitted`、`Axiom`、`Parameter`）。

## 发现的问题
- **QCP**：(a) 整目标 `csimpl` 在 AVX2 向量结构体上极慢，需手工一步展开；(b) 指针实参类型不同（`__m256i*` 对 `__m256i_u*`）直接 fatal error；(c) `÷` 是 `Z.quot`，`lia` 前要换成 `Z.quot_div_nonneg` 等；(d) QCP 不支持函数内 float 数组初始化（R45 解决了它）。
- **bug 线索**：beta 的 NaN 符号差异（上面的反例）；差分测试证明目标与源对 beta 有限非零逐位等价。
- **环境**：沙箱里后台任务默认 10 分钟被杀，必须显式 `timeout`；子进程在每次工具调用的 PID 命名空间外，`ps`/`pkill` 看不到。

## 重试与失败记录
- 早期：AVX2 整核 chunk 因整目标 `csimpl` 超过 1800 s → `ModelUnf.v`；9 个 chunk 剩余目标 → `FloatSplit`、`mask_prefix`、`landcase`。
- `check-override-1..10`、`run-final1..4`：工具钉随工具版本漂移（v1.10 → v1.12.1）、`Print Assumptions` 文件名、白名单缺 `addr_of_arrow_field`、见证门禁的 `set` JSON 序列化 bug（`TypeError`）等，均已修正；此阶段缺 R45，x86 门禁为 BLOCKED（exit 3）。
- v1.14 合入后：`run-final5` 与 `run-dbg1`（调试）因我同时开了重复运行而被我主动停止；`run-final6` 在 10 分钟的后台默认时限被杀（QCP 尚未结束）；`run-final7` 显式 `timeout` 7200 s，exit 0。
- 已删除（监督者 11-08/11-09 批准，日志在 `logs/`）：`runs/`、`run-ovr1/4/5/7/8/9/10`、`run-final1..6`、`run-dbg1`。

## 差分测试（目标生成阶段，沿用）
- `bash target-gen/run_suite.sh > logs/suite_final.log`：x86 源（gcc -mavx2 -mfma -ffp-contract=off）对 RVV 目标（zig clang 20.1.2，QEMU 7.2 与 11.1.3，VLEN 128/256/512）15801 次调用、2,422,935 个元素；beta 有限非零不一致数为 0。
- 穷举 2^32 输入（`target-gen/run_exh_sharded.sh`），prescale = beta = 1，alpha = 1 和 0.7，VLEN 128/256/512，QEMU 7.2 与 11.1.3 全部 IDENTICAL（`logs/exh_full_*.log`）。
- 变异测试 `logs/mutants.log`：10 个变异 9 个被检出；未检出的 `vmfle` 替换 `vmflt` 语义等价。

## 下一步
1. 监督者复检：从空目录运行 `python3 proof/check.py --jobs 32 --run-dir <空目录>` 应得 rc = 0。
2. 请监督者裁定上面"需要监督者留意"的第 1、3 条，以及 C-009 是否归入 C-017 的 NaN 族。
3. 包里还有历史编译产物（`x86/proof/*.vo` 等）；`check.py` 的复制会忽略它们，监督者可在复检前清理。
