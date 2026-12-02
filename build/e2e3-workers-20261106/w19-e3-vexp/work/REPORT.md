# W19 E3-03 f32-vexp NEON ↔ FMA3（rational-3-2-div）报告

## 结论

**整包证明与全部门禁在开发运行里都通过，但 `proof/check.py` 的最终整包运行（含 NEON QCP，预计 4–6 小时）还没有跑——需要监督者在没有"单条命令 2 小时"上限的环境里执行。** 在此之前这不算完成。

- **主结果：原版 A、B 不等价**，只在 NaN 输入上不同（A 返回 NaN，B 返回 +0.0；x86 `max_ps/min_ps` 对 NaN 取第二个操作数，原版钳位把变量放在前面）。门禁 `original_inequivalence` 在**原版 kernel 上**执行复现（2^32 个输入逐位穷举，A 在 qemu-aarch64、B 在宿主机，另有 7 个 NaN 探针），并有 lane 层 Coq 定理 `exp_lane_nan_counterexample`。登记为 XN-005。
- **条件结果（`[VEKTO-V-候选]`）：A ≡ B_fixed**，输入域不缩小；B_fixed = 原版 B + `variants/b_fixed.patch`（钳位操作数换位）。三个单元（NEON A、FMA3 B_fixed、`equivalent`）的整核 QCP 证明全部完成，无 Admitted，`Print Assumptions` 只出现白名单公理。

## 最终命令（交给监督者）

```
cd /srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w19-e3-vexp/work
proof/run_final.sh <空目录>        # 等价于：python3 proof/check.py --jobs 32 --run-dir <空目录>
```
没有任何 `--update*` / `--dev-*` 开关；`status.json` 记录完整命令行。需要无单条命令 2 小时上限的 shell：NEON 整核 QCP 本身约 3.3 小时（监督者代跑实测 11735 s，`rechecks/w19dev`），其余约 1.5–2 小时。

## 开发运行与门禁结果（均 `passed=false`，因为带了开发开关）

| 运行 | 命令 | 结果 |
|---|---|---|
| dev1：FMA3 B_fixed + `equivalent`（含 QCP） | `check.py --jobs 32 --run-dir runs/dev1 --update-lowered --dev-skip neon,difftest,orig,identity`（`logs/check_dev1.out`） | 全部任务 rc=0（QCP、全部证明、两个 Final、两个见证）；写出 `proof/lowered/{fma3,equiv}` |
| dev3：除 NEON 外整包，**identity 门禁开** | `check.py --jobs 32 --run-dir runs/dev3 --dev-skip neon`（`logs/check_dev3.out`） | identity 通过；145 个任务 rc=0（含两个差分链、原版不等价穷举）；`runs/dev3/status.json` |
| NEON 前端 | 监督者代跑：`check.py --update-lowered --dev-skip fma3,equiv,difftest,orig,identity`（`rechecks/w19dev.log`），QCP 11735 s | 写出 `proof/lowered/neon/{pp,lower,unit,qcp,strategy}`；新 goal 291 个 VC，287 个字段 |
| dev4：NEON 证明（复用 lowered QCP，不重跑 QCP） | `check.py --jobs 32 --run-dir runs/dev4 --dev-reuse-qcp neon --dev-skip fma3,equiv,difftest,orig,identity`（`logs/check_dev4.out`，87 分钟） | 175 个任务全部 rc=0：`neon-genproof`、手工模块、128 个自动证明块、`a_unit_final`（`Print Assumptions` 287 个字段）、`Witness-neon` |
| 最终门禁（开发模式） | `check.py --jobs 8 --run-dir runs/merged --dev-gates-only`（`dev/mkmerged.sh` 把 dev3 与 dev4 合并；`logs/check_gates.out`） | 全部门禁 true：identity、lowering、qcp_goals_match_lowered、contracts_match、b1_scan、compile、print_assumptions、intrinsic_difftest、original_inequivalence、call_closure、nonemptiness_witness |

- **Print Assumptions：** NEON 287、FMA3 565、`equivalent` 20 个字段，加 bridge 定理 4 条；出现的公理全部在 `proof/assumptions-allowlist.txt`（STANDARD 白名单），没有 `addr_of_arrow_field_inv`（门禁显式拒绝）。
- **B1 扫描：** `python3 proof/lib/scan_goal.py <goal>`：NEON 291 个 VC / 19027 个 LHS 原子、FMA3 602 / 927、`equivalent` 10 / 32，**均为 0 条同址重复**。
- **契约相等：** bridge 里两个 kernel 的合同与证明函数体时的合同逐 token 相同（只做空白归一化，带函数名与签名）；`bridge.c` 由 `spec.c` 与两个单元重新生成并逐字节比较。
- **指令差分（check 里重跑，Coq 数据重新生成）：** NEON（qemu-aarch64）MIN/MAX/MUL/DIV/ADD/SUB/SHL23 各 21024、FMA 52768、GLOW/GHIGH/SEL/DUP/RU/RF 各 20000，0 不一致（逐比特）；x86 128 位类各 21024、FMA 52768、256 位类各 20000，除 FMA 外逐比特，FMA 按"两边都是 NaN"（模型里 x86 FMA 的 NaN 载荷是抽象的，`tolerant_classes=["FMA"]` 写进 ledger）；x86 列表层 W13 的 117607 例 + 本包 9600 例（含对**原版** `xnn_sll_f32` 头文件函数体的直接执行），全部通过。
- **原版不等价：** NaN 探针 7 个输入（A 为 NaN，B 为 `00000000`）；2^32 穷举（`exh`、`exhmix` 各 4096 块）：非 NaN 输入不同的块 0，NaN 输入不同的块 16；B_fixed 与 A 在 2^32 输入的全部 7 列（含 NaN 载荷哈希）完全相同。
- **非空性见证：** NEON kernel 合同、FMA3 kernel 合同、`equivalent` 的 Require 各有一组具体内存状态（`proof/witness/`），Coq 编译通过。

## NEON 部分本轮做了什么

- **手工证明重配：** 新注解（不变式里用线性事实 `(batch>>2)*4 == batch` 代替析取）使 NEON 手工 VC 从 W13 的结构变为 `entail_wit_1/2/4/5`、`return_wit_1/2`、`partial_solve_wit_122_pure`，加 `store_tail/setexp/qd_round` 的包装函数。`proof/gen/neon_manual.py` 的映射表和 `proof/gen/neon_manual/*.txt` 已重写：循环入口/保持/出口都是 `(E) \/ (S)` 形状（先 `left.`）；尾部 `return_wit_1` 按 batch ∈ {4,8,12} 分三种情况；`entail_wit_5` 按 batch ∈ {0,4,8,12}；`partial_solve_wit_122_pure` 靠新增引理 `shiftr_mul4`（`proof/coq/AvxShim/NeonMan.v`）。
- **两条自动 VC 用显式证明替换**（`proof/gen/neon_override.v`，由 `gen_auto.py` 的 override 机制并入）：
  - `partial_solve_wit_122`：尾部 `xnn_store_tail_f32(output,&vy,batch>>2)` 的长度实参被不变式改写成 `Z.shiftr ((Z.shiftr batch 2) * 4) 2`，通用 `vcn` 收不了最后两条纯目标，显式用 `shiftr_mul4` 收尾。
  - `partial_solve_wit_77`：通用 `vcn` 超过 2 小时（单独编译也一样），其余同类 VC 约 17–35 分钟。用 `timeout` 逐步计时定位到 `entailer!` 里的 `andp_cancel`/`sepcon_cancel`：每个堆原子（值是几千个节点的项）要在另一侧大项里做 `context[x]` 搜索，77 号刚好跨过阈值。先用 `remember` 把每个 `p # Float |-> v` 的 `v` 抽成新变量，匹配就变得很快，剩下的只是 struct 地址形式差异，由 `vcn_fast` 原有的收尾步骤收掉；该块 16 分钟编译完。这是证明层的写法，没有改规格。
- **分块：** NEON 自动 VC 分 128 块（`CHUNKS['neon']`，原 64），`check.py` 里每个文件 `timeout 7200`；最慢的块约 2000 s。
- 标注缺陷修复（来自上一轮）：循环不变式补 `unused_params == unused_params@pre`；`xnn_store_tail_f32` 的 Assert 补 `qcpp_v == qcpp_v@pre`。

## 修改清单

- `impl/`：A、B 原版，逐字节相同；sha256 在 `ledger.json`（A `e0b9f1ba…79f1aa`，B `65fdf371…761312`），门禁里与 `benchmark/XNNPACK` 逐字节比较。
- **规则工具：** 包内 `tools-vendor/rvv_ptr_lower/` 是仓库当前工作树版本（v1.14.0，仓库内尚未提交）的逐字节拷贝，`rvv_ptr_lower.py`、`config.json`、`config-neon-xc.json` 的 sha256 钉在 ledger；NEON 用 `--isa neon --preprocessed --config config-neon-xc.json`（X-C），x86 用 `--isa x86 --preprocessed`。**没有手改源码，没有私有改写脚本。** `config-neon-xc.json` sha256 为 `df022550…fab7`（v1.14.0，不是 v1.12.1 的 `5b066e6f…`）。
- **B_fixed（`[VEKTO-V-候选]`）：** `variants/b_fixed.patch`；门禁用 `patch -o` 把它打在 `impl/` B 上，结果必须等于 `variants/fixed/…fixed.c`。
- **新增条件（`spec.c` 里已标注，依据见 ledger）：** C2（输入后可读 3 个 float；A 的尾部 `vld1q_f32` 读满向量，XNNPACK 的 `XNN_OOB_READS`/`XNN_EXTRA_BYTES`）、C-018（输入输出互不重叠）、类型事实（`0 < batch`、`batch%4==0`、`n ≤ 2^61−1`）。输入取值不受限制（NaN、Inf、非规格数都在域内）。
- **环境前提（ledger）：** x86 MXCSR=RNE、DAZ/FTZ 关；AArch64 FPCR.RMode=RN、FZ=0、DN=0。`mask_table_avx_f32`（文件作用域静态表）QCP 在函数入口不给资源，B 的合同和 `equivalent` 的 Require/Ensure 里带 `IntArray::full(mask_table_avx_f32,14,avx_mask_table)`（**请监督者确认**这个写法）。
- **共享合同/lane 库（函数式，ledger 记路径与 sha256）：** `contracts/neon/{NeonLanes,NeonLanesExp}.v`、`qcpo_neon_f32.h`；`contracts/x86/{decls.h,X86Lanes,X86LanesExp,X86LanesExpFixed,X86Model}.v`、`lanes/*.v`。**请监督者审阅的非函数式合同：** `qcpo__mm256_castsi128_si256`（上 128 位按 Intel 文档未定义，写成 `exists U, …`；唯一使用者 `xnn_sll_f32`（无 AVX2 分支）用 `_mm256_insertf128_si256(…,1)` 覆盖了它，已证 `sll_chain_eq`）。
- **门禁相对 W13 的改动：** 契约比较按 token（空白归一化，括号旁空白也归一）；`equivalent` 文本与 spec.c 比较；`bridge.c` 由 `gen_equiv_unit.py` 重新生成并逐字节比较；原版不等价 2^32 穷举门禁；差分数据重新生成；`status.json` 记完整命令行；开发开关（`--update-lowered`、`--dev-*`）使 `passed=false`；Section 的 `Variable/Hypothesis` 被禁止文本检查拒绝，`ExpX86Loop.v` 已改成显式参数。本轮 `--dev-gates-only` 开发模式让我能在不重跑 4–6 小时的情况下验证门禁代码，抓出并修了两处门禁缺陷（括号旁空白导致合同比较误报；`ExpAssume.v` 多个 `Print Assumptions` 块的解析）。

## 发现的问题与风险

1. **harness 限制：** 后台命令 `timeout` 上限 7200000 ms，默认 10 分钟，到点整个进程树被杀。NEON 整核 QCP 约 3.3 小时，所以最终整包运行必须在无上限环境。
2. **QCP 性能（供工具组）：** 同一个 kernel，NEON 的结构体字段原子形式比 x86 的数组原子形式慢两个数量级（16 路循环体同时活着 ~200 个原子）；纯断言里的析取使状态分裂（已用线性事实规避，执行阶段从 ~3.3 小时降到 ~70 分钟，但 VC 生成阶段仍很长）；`entailer!` 的 `cancel` 对"值是大项"的原子是 O(原子数 × 项大小²) 量级（77 号 VC 超过 2 小时）。若规则工具对 NEON 向量输出数组字段形式，或 QCP 提供 `float32x4_t` 的聚合原子，这类单元会快很多。
3. **证明时间余量：** NEON 自动 VC 每块 ~15–35 分钟（`pp_lite` 的 `poly_store_unfold` 就要 ~1000 s）；`check.py --jobs 32` 里最慢文件约 2000 s，远低于 7200 s；若机器更忙，余量约 3 倍。
4. **XNNPACK 偏离：** `f32-vexp-fma3-rational-3-2-div`（同一钳位模式的其他 FMA3/AVX 变体需另查）对 NaN 输入返回 +0.0；修复是钳位操作数换位，A 与 B_fixed 在 2^32 输入上逐位相同。
5. **未在整包里跑过的只有一件事：** NEON 的 QCP 步骤在 `check.py` 内部重跑后是否与 `proof/lowered/neon/qcp` 逐字节相同（x86 与 `equivalent` 的同类比较已在 dev1/dev3 通过；QCP 是确定性的，监督者代跑的结果即这份 lowered）。

## 重试记录

- NEON 整核 QCP：上一轮（旧注解）rc=0 但 goal 缺 `unused_params`/`qcpp_v`；本轮自己重跑 3 次均在 2 小时被杀；之后由监督者代跑成功。
- NEON 自动 VC：第 1 次默认后台超时被 10 分钟杀；第 2 次 60/64 块通过其余被 2 小时杀；之后改 128 块、可续跑的开发流程（`dev/neonN.sh`），`partial_solve_wit_122` 与 `_77` 因上面的原因先后失败，改显式证明后通过。
- check.py：第 1 次开发试跑被禁止文本门禁拒绝（Section `Variable`）；第 2 次 `Witness-bridge` 失败（存在量词元组顺序）；差分门禁、门禁代码在 `--dev-gates-only` 里各抓出一处。
- 工具调用层面：`pkill -f` 误杀自己的 shell；`nohup … &` 随调用结束被回收；探针命令里 `Timeout` 应为 `timeout`（小写战术）。

## 残留进程

没有已知残留的 coqc/qcp（后台任务都已结束或被终止）。

## 目录说明

包的组成：`impl/`、`variants/`、`spec.c`、`spec/observation.v`、`proof/{check.py,bridge,lowered,coq,c,gen,annotations,lib,witness,mkledger.py,run_final.sh}`、`contracts/`、`shim/`、`tools-vendor/`、`difftest/`、`ledger.json`。`dev/`、`runs/`、`logs/` 是我的开发现场与运行记录，不是包的一部分（不在 ledger 的 trees 里）。
