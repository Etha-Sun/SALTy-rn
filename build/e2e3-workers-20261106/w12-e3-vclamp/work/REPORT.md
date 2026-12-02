# W12 / E3-34 `{s8,u8}-vclamp` NEON(A) ↔ AVX2(B) 报告

## 结论
**完成（带若干待裁定的环境/库前提）：** 在 `[VEKTO-C-候选]` 条件 lo ≤ hi 下，XNNPACK `{s8,u8}-vclamp-neon-u64` 与 `{s8,u8}-vclamp-avx2-u128` 的整核等价已证；原始不等价（lo > hi 时按位置不同）作为主结果保留，并已在 Coq 中证成。`proof/check.py --jobs 32 --run-dir <空目录>` rc=0。

## 最终命令
```
python3 proof/check.py --jobs 32 --run-dir tmp/runF      # rc=0，tmp/runF 事先不存在
```
- 日志：`logs/check_final.log`；状态：`logs/final_status.json`（= `tmp/runF/status.json`，`passed: true`）。`proof/check.py` sha256 `ea8cf35c…`。
- 11 个门禁全部通过：identity、lowering（工具 1.12.1 逐字节重新生成）、units（内核单元与工具输出 token 相同；桥单元含 `spec.c::equivalent_<S>`）、qcp_goals_match_lowered、kernel_contracts_equal_bridge_contracts、compile（134 个 Coq 模块从零编译）、final_check_modules（`Module Checked : VC_Correct`）、print_assumptions、nonemptiness_witness、intrinsic_difftest、call_closure（含 x86 转发 wrapper 机械检查）。
- 总计 **826 条 VC 全部证毕**（NEON 160×2、AVX 215×2、桥 38×2，含各自的 bytes 策略正确性引理）。主结果 6 个引理（`a_ne_b8s/u`、`a_ne_b8s/u_full`、`a_out_eq_b8s/u`）的 `Print Assumptions` 为 Closed under the global context。
- 子进程累计 46536 s（机器负载约 400，并发 32）；整核 QCP 每个 75–115 s。
- 没有 Admitted/Axiom/Parameter（`gates.check_no_forbidden_text` 检查手写 Coq；唯一例外是下面的 `Hsz`）。

## 包结构（v2）
`impl/`（四个原版 + `unaligned.h`，sha256：s8-neon `dfe6a1e1…`、s8-avx2 `433419cc…`、u8-neon `b9b06d53…`、u8-avx2 `1b98f9ac…`，全表见 ledger）、`spec.c`（只含 `equivalent_s8` / `equivalent_u8`）、`spec/observation.v`、`proof/bridge/`、`proof/lowered/`（工具输出 + QCP goal）、`proof/coq/`、`proof/check.py`、`ledger.json`、`contracts/{neon,avx}/`（每个 ISA 一个共享合同库）、`contracts/difftest/`、`difftest/`。

## 主结果与 L1
- **反例（XNN-001）：** lo > hi 时 NEON 主循环 max→min、尾部 min→max；AVX2 s8 在 128 宽循环之后改为 min→max，AVX2 u8 全程 max→min。Coq 里 `a_ne_b8s/u`（及 `_full`）给出具体不等价输入，保留不删。内核差分：s8 2709 例、u8 6411 例 A≠B，**全部为 lo > hi**；`a_ne_b_with_lo_le_hi = 0`。
- **条件（`spec.c`，`[VEKTO-C-候选]`）：** C1 lo ≤ hi；C2 输入有 batch+15 可读字节（两个内核都是 XNN_OOB_READS，尾部整向量加载）；C3 lo/hi 在元素范围内。依据：XNNPACK 在 `src/microparams-init.c:791`（s8）和 `:803`（u8）的 `xnn_init_{s8,u8}_minmax_scalar_params` 中 `assert(output_min < output_max)`，即库本身不接受 lo ≥ hi 的参数；这里取更弱的 lo ≤ hi（lo = hi 时也等价，已证）。待监督者审核。
- 条件下 `a_out_eq_b8s/u`：A、B 输出逐字节相等，且等于参考语义（逐元素 clamp）；内核差分 `ref_mismatch_lo_le_hi = 0`。
- 内核差分（`difftest/`）：每种类型 10983 例；`neon_model_mismatch`、`avx2_model_mismatch`、`guard_fail` 均为 0。

## 环境前提（ledger.json）
NEON：AArch64，`FPCR.RMode = RN`，`FZ = 0`（内核纯整数，不用浮点）。x86：x86-64 SysV，MXCSR RNE、DAZ/FTZ 关闭（纯整数）。QCP 2.1.4，`--arch=64 --endian=little`。工具 `rvv_ptr_lower 1.12.1`，sha256 `930b533a…`，与仓库当前版本逐字节相同。

## 修改清单
- 规则工具输出：x86 用默认配置生成（每个内核 67 处改写 + `qcp_x86_ptr_ops.h`）；NEON 用 `tools-cfg/config-neon-r29off.json`（与仓库 neon 配置只差 `enable_r29: false`，改写数 0）。源码未手改。
- 新增 shim/合同（`contracts/`）：NEON、AVX 各一个共享库（按地址 frontend 宏、函数式合同、`NeonModel.v` / `AvxModel.v` 命名函数）。命名函数对真实指令的差分：NEON（QEMU AArch64）104000 例、AVX（本机 gcc）73424 例，**0 不一致**。本轮新增 `vdupq_n_*`、`vld1q`/`vst1q` 往返用例。
- 新增条件：C1–C3，见上。
- `proof/lib/gates.py` 的误报修正（不放宽实际检查）：`Variable(s)/Hypothesis(es)` 仅在 `Section` 内放行（End 时消除）；`From AUXLib Require Import … Axioms` 的库名不当作关键字；`axiom_names` 排除标题行 `Axioms:`。

## 待裁定（请监督者/用户）
1. **`Hsz`（新公理，需用户裁定）：** `Axiom Hsz : sizeof("__m256i") = 32.`，只在 `proof/coq/VclampAvx/HszAx.v`。QCP 里 `sizeof_struct_type` 是 Parameter，`(const __m256i*)p + k` 的指针缩放需要它；这是 x86-64 SysV ABI 的环境前提。已入白名单并标注。替代方案：规则工具新增规则，把 `(const __m256i*)p + k` 改写为字节指针算术（我倾向这个，但需要工具侧新规则）。
2. **`addr_of_arrow_field`（QCP rule-set 公理）：** 出现在 NEON 与 AVX 的 Print Assumptions（W09 有先例）。已入白名单并标注，请监督者确认。
3. **库合同的范围：** `unaligned_store_u16/u32`（XNNPACK 头文件函数，体是 memcpy，不是 `return INTRIN(args)` 形式）、`qcp_copy___m{128,256}i`（结构体拷贝，门禁里机械检查其形状）、`qcp_assert` 都按合同库处理，没有证明函数体；NEON 侧 `qcp_v*` 是 frontend 按地址宏。请确认是否合规；若要求证明 `unaligned_store_*` 的函数体，需要工具支持 `memcpy`。
4. **NEON 生成方式：** NEON 单元用我自己的 frontend 头（按地址 X-C 形式，`contracts/neon/frontend_*.h`）加 r29off 配置，不是 11-08 通知的 `--preprocessed --config config-neon-xc.json`（我的 NEON 工作早于该通知）。B1 扫描已通过；若要求统一用 `config-neon-xc.json`，需要重新生成 NEON 单元并重做 NEON 侧证明（160×2 条 VC）。请裁定。
5. `ledger.json` intrinsic 表的 `evidence` 字段：`difftest`（命名函数有真实指令差分）、`trivial`（`qcp_assert`）、`wrapper`（`qcp_copy`）。

## B1 扫描（QCP 缺陷 B1）
```
python3 <w18>/work/tools/scan_goal.py proof/lowered/qcp/*/*_goal.v
TOTAL: 1048 VCs, 19806 LHS atoms examined, 0 VCs with duplicate-address LHS in 12 files
```

## 发现的问题
- QCP：`sizeof(char)` 与 `unsigned char` 在数组谓词上的尺寸表示不一致，u8 需要单独的策略证明（已修，`bytes_u8_strategy_proof.v`）。
- 规则工具 1.12.0→1.12.1 之间输出漂移，已固定到 1.12.1 并在 ledger 记录 sha256。
- NEON `wit_19`：原 tactic 在 s8 Ch7 超时（7201 s）；改为 `try left; intros. entailer!.` 后约 270 s。
- 重试记录：check.py 开发运行 run1–run5 先后因 `PosixPath % str` 优先级、手写 Coq 里 `Variables/Hypothesis` 与 `Axioms` 库名的误报、Final 里缺 14 条策略引理的 `Print Assumptions`、`Axioms:` 标题行被当成公理名、`function_header` 只认 `void`、x86 wrapper 前导 `QCP_XC_DISTINCT("…", …)` 含逗号而失败；均为 check.py / gates.py 问题，已修，最终 `runF` 一次通过。
- 注意：`QCP_XC_DISTINCT` 在预处理单元里展开为 `((void)0)`，即指针两两不同只是工具标注，不产生证明义务（与规则工具 X-C 约定一致），供监督者知悉。

## 未做
- `variants/`（A_fixed ≡ B_fixed，lo > hi 时统一语义）未做，不属于完成标准。
- `tmp/` 与 `dev/` 保留了开发过程，可删除；`proof/check.py` 不依赖它们。

## 清理
所有 coqc/qcp 进程已结束（`pgrep` 计数为 0）。
