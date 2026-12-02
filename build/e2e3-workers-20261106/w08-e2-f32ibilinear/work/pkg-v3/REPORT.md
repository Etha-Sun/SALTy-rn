# W08 报告：E2 f32-ibilinear（SSE u8 → RVV u4v）

## 结论
**完成（SSE 与 RVV 两侧；HVX 未做）：** 在空运行目录 `runs/full1` 下运行 `proof/check.py` 得到 rc=0、`passed=true`，10 道门禁（identity、lowering、units、qcp_goals_match_lowered、compile、final_check_modules、print_assumptions、nonemptiness_witness、intrinsic_difftest、call_closure）全部通过；SSE u8 内核（x86 出参形式 X-C）与 RVV u4v 内核（VLEN 128/256/512）均证明与同一规格等价（经桥 `equivalent`）。没有 `manual-rewrites`（无需人工审核补丁）。待监督者审核的只有条件 C-008（用户已确认）、C-013、C-014（已作为全局条件采纳）。

## 最终命令、退出码、运行目录
- 命令（目录 `work/`）：`dev/e scratch/runcheck2.sh full1`，其内容为 `python3 proof/check.py --jobs 32 --run-dir runs/full1`（运行前 `rm -rf runs/full1`，即空目录）。
- rc=0；`logs/check-full1.log` 末行 `{"passed": true, … "modules": 64}` 与 `rc=0`；详细状态 `runs/full1/status.json`。运行时间约 2 小时 57 分（20:01–22:59），机器负载 300–1000，其中 SSE 整核 QCP 符号执行约 21 分钟，RVV 三个 VLEN 的 QCP 各约 1 分钟。
- `Print Assumptions`：769 条义务（RVV 3×143 + SSE 274 + 桥 + 两个 RVV strategy + `uint_full_undef` strategy 等）全部只含白名单公理（stdlib：`classic`、`functional_extensionality_dep`、`propositional_extensionality`、`ClassicalDedekindReals.*`；QCP `CNotation.*`、`Snaive_C_Rules64.eval_addr`）。本包没有向白名单新增条目，没有 `Admitted/Axiom/Parameter`。
- 调用闭包（status.json `call_closure`）：`equivalent`→桥；`xnn_f32_ibilinear_ukernel__sse_u8`→`IbSse/kernel`（已证）；`xnn_f32_ibilinear_ukernel__rvv_u4v`→`IbRvv{128,256,512}/kernel`（已证）；其余均为 intrinsic（RVV 7 个、x86 14 个，来自共享合同库）。
- 非空性见证：`proof/witness/NonEmpty.v`（`output_pixels=1`，`channels=4` 字节，`output_increment=0` 等具体输入，两侧输出数组同为 `Out`），`Witness 0`。
- 之前的运行（均已失败或被取代）：`runs/run1`（rc=1，禁词扫描误伤 `AUXLib.Axioms` import，已改 `proof/lib/gates.py`：只去掉 `Require … .` 句子后再扫，真正的 `Axiom/Axioms` 声明仍禁）；`runs/run2`（RVV 侧通过，只剩调用闭包缺 SSE 内核，rc=1）。

## 源与目标
- **源**：`xnn_f32_ibilinear_ukernel__sse_u8`，`src/configs/ibilinear-config.c:85`（x86 且 `XNN_ENABLE_SSE`、`xnn_arch_x86_sse`）；回退 `scalar_u2` 在 `:89`。**偏离设计：** x86 上没有 AVX 版 f32-ibilinear 注册，源是 SSE。sha256 `624a412b…ae37`。
- **RVV/HVX 的 config 回退：** `ibilinear-config.c:96`（`#else`）回退 `scalar_u2`（sha256 `264964d7…8eda31`），日后的性能基线。
- **目标：** `impl/f32-ibilinear-rvv-u4v.c`，sha256 `2b856d32…a16dc`，e32/m4，`vsetvl` 条带循环，无 FMA，运算顺序同源（t = tl+(tr-tl)·ah，b = bl+(br-bl)·ah，o = t+(b-t)·av）。目标生成 1 次尝试，无失败，已冻结（`ledger.json: target_generation`）。
- 目标 RVV 差分（忠实性证据，非证明）：`difftest/run.sh …` rc=0，96 行 0 不一致，FMA 变体与 αh/αv 互换变体两个负对照被检出。无 XNNPACK bug 线索。

## 包结构（v2）
`impl/`（原版，只核身份）、`spec.c`（只有 `equivalent`）、`spec/observation.v`、`proof/bridge/`、`proof/lowered/`（`rvv/`、`x86/` 为规则工具输出；`IbRvv*`、`IbSse`、`IbBridge`、`IbStrat` 为 QCP 生成的目标，check.py 现场重新生成并逐字节比较）、`proof/coq/`（手写证明：`IbRvv/`、`IbSse/{Lanes.v,header.v.in,tac.v.in,chunks/c0..c15.body.v}`、`IbStrat/*_strategy_proof.v`）、`proof/witness/NonEmpty.v`、`proof/check.py`、`proof/lib/`、`shim/rvv/`、`shim/x86/`（各 ISA 一份共享合同库）、`proof/difftest/`（`README-rvv.md`、`README-sse.md`）、`ledger.json`。
- **规则工具：** `tools-vendor/root/tools/rvv_ptr_lower` = 仓库 v1.10.0 的逐字拷贝：`rvv_ptr_lower.py` sha256 `16d95282818eb4fc95c1624677ad5b940f62af02811dc64e1f982fb99179dfb0`，`config.json` sha256 `fb8cdc1135f89fa5cf15174dee0a82b318f173c1d2ccdc7070fec87311248581`（记入 ledger）。RVV：16 处改写、0 拒绝；x86：`--isa x86` 输出出参形式（`qcpo_*`、`qcp_copy___m128`），0 拒绝。**没有 `manual-rewrites`，没有 QCP do-while 崩溃出现在工具输出上。**
- SSE 内核证明分 16 个块（`chunks/c0..c15.body.v`，共 274 条 `proof_of_*`，与 QCP 目标一一对应，`gen_checked.py` 断言精确覆盖，无 `Admitted`），加最终模块 `IbSse.Checked_kernel : VC_Correct`。RVV 内核 7 个块 143 条，每个 VLEN 命名空间各编一遍。

## 修改清单
**规则工具输出：** `proof/lowered/rvv/*`、`proof/lowered/x86/*`（v1.10.0，check.py 现场重新生成并比较；x86 为 lowering.json、normalization.json、normalized.c、qcp_x86_ptr_ops.h、qcp_x86_ptr_ops.proto.h）。

**条件（均写在 `spec.c` 的 `[VEKTO-C-候选]` 与 `ledger.json: conditions`）：**
- C-008：每个像素的四行窗口加 12 字节余量位于同一个只读数组 F。依据：SSE u8 在最后一个不满的向量处越界读最多 3 个 float（XNNPACK 以 `XNN_OOB_READS` 标注允许）；**用户已确认**（MSG-02/03，设计折衷）。
- C-013（原本包内候选 C-009）：`out_sse` 与 `out_rvv` 起始内容相同（`Out`）。依据：两内核都不写像素间 `output_increment` 间隙，整数组比较只在共同初始内容下才有意义；**监督者已采纳为全局条件**。
- C-014（原 C-010）：`input/T`、`weights/W`、F、`out_sse`、`out_rvv` 两两分离（分离合取）。依据：两内核对 `input`、`weights`、`output` 均带 `restrict`，重叠为 UB；**监督者已采纳为全局条件**。
- 注：`spec.c` 里只改了注释中的编号（C-009→C-013、C-010→C-014），形式内容不变。

**新增 intrinsic 合同（函数式，lane = 具名 Coq 函数）：**
- RVV（`shim/rvv/decls.h.in`，7 个）：`__riscv_vsetvl_e32m4`（RVV 1.0 非确定三段关系）、`qcp_assert`、`qcp_p_vle32_v_f32m4`、`qcp_p_vse32_v_f32m4`、`qcp_p_vfsub_vv_f32m4`、`qcp_p_vfadd_vv_f32m4`、`qcp_p_vfmul_vf_f32m4`；尾部 lane 任意值。差分 `rvv_difftest.py`（QEMU 7.2，VLEN 128/256/512，frm=RNE）0 不一致。
- x86（`shim/x86/decls.h`，14 个，出参形式 `qcpo_<intrinsic>(out, args)` 与 `qcp_copy___m128`）：`_mm_add_ps`、`_mm_sub_ps`、`_mm_mul_ps`、`_mm_unpacklo_ps`、`_mm_movelh_ps`、`_mm_movehl_ps`、`_mm_loadu_ps`、`_mm_loadl_pi`、`_mm_undefined_ps`、`_mm_storeu_ps`、`_mm_storel_pi`、`_mm_store_ss`、`qcp_copy___m128`、`qcp_assert`。契约形式 `UIntArray::full(v->s, 4, lanes)`，lanes = `SseLanes.v` 的具名函数。差分 `proof/lib/sse_difftest.py` + `proof/difftest/sse_dt.c`（gcc 本机，MXCSR 0x1f80 并读回），2 个 seed，加/减/乘各 19552 例等，0 不一致，NaN 模型 lane 按"硬件也是某 NaN"放宽（payload/符号不比，数量见 status.json），非 NaN 逐位；负控制全部被检出。**`storel_pi` 契约注：** 写且只写低两个 lane（`ib_write(L, s, sse_storel_vals)`），其余单元保持不变；`store_ss` 只写 lane 0；`_mm_undefined_ps` 的各 lane 为任意值（`uint_full_undef`），内核从不读取。环境前提：x86 MXCSR=RNE，DAZ/FTZ 关（ledger `environment_premises`）。

**新增 Coq 引理/库：** `RvvLanes.v`、`SseLanes.v`（lane 函数）、`Model.v.in`/`Model.v`、`IbSpec.v`（`ib_run`、`ib_geom`、`ib_rows_ok`…）、`Lanes.v`（RVV 与 SSE 各一份，含地址 `Z.rem/Z.quot` 事实、`land_tail`）、`tac.v.in`（`pure_tac`、`aux_tac`、`sse_step` 等）、`Refl.v`、`NonEmpty.v`、三个 strategy 证明（`float_array`、`ptr_array`，以及 SSE 用的 `uint_full_undef`：含 `full_to_undef_full`，把 `UIntArray::full` 转为 `undef_full`）。

**前端改动：** `frontend.h.in`（RVV）与 `shim/x86/frontend.h`：`qcp_assert` 取代 `assert()`；循环不变式 `inv_inner/inv_outer`（RVV 内层加 `0 <= c`，强化不变式，不改规格），SSE 同样提供 `inv_*.in` 与 `assert_tail.in`（尾部 `c&8`、`c&4` 分支的断言）。

**QCP 的问题与证明难点：**
- **F4（SIGSEGV）：** 外层 do-while 带 Inv、内部 for 带 Inv、之后跟 `if` 时 QCP 2.1.4 段错误，最小复现 `sse/probe/pK6.c`（`pK8.c` 中间加 `c = c;` 通过）。v1.10 的 X-C 输出形式下，整核符号执行成功（`scratch/sse2/`、check.py 的 `IbSse-kernel-qcp`），没有走 `manual-rewrites`。**F5：** 旧按值形式需 `which implies` 注解绕过；X-C 形式不再需要。
- **整核 QCP 很慢：** SSE 整核符号执行约 17–21 分钟（RVV 约 1 分钟），门禁超时设为 7200 s；按值形式此前 1 小时未完成（W10 数据）。
- **`entailer!` 的 `nia` 挂起**（RVV VLEN 128 > 7 分钟）：改 `entailer_with ltac:(lia)`。
- **大框架蕴含慢：** `entail_wit_2`（SSE）的 `andp_cancel`/`simpl` 极慢（c0 块编译 >15 分钟）。解决：先用 `andp_lift` 循环把纯合取式逐个提出，再 `sepcon_assoc_change; sepcon_cancel`，最后只剩小残差；脚本 `proof/coq/IbSse/scripts/entail_wit_2.txt`。
- `uint_full_undef` strategy：QCP 对 `__m128 {unsigned int s[4]}` 出参对象的 `undef_full` 需要专门的 strategy，已做并证明（`proof/coq/IbStrat/uint_full_undef_strategy_proof.v`）。
- 通用：合同需用 Zlength 形式；strategy 文件须带全 Extern 列表；`÷` 是 `Z.quot`，`%` 是 `Z.rem`；fp32 的 `==` 对 NaN 为假，规格用 `fp32_is`；`repeat split` 会穿过 `forall` 定义；`lia` 对 `16 mod 8 = 0` 失败（用 `reflexivity`）；`**` 左结合，peel sepcon 应从右开始。

## 重试与失败记录
1. 全量运行无逐条超时挂起 17 分钟以上 → 开发期加 `timeout`，分片并行。
2. `entailer!` 在 RVV `entail_1/2` 挂起 → `entailer_with ltac:(lia)`。
3. RVV wit 39 缺 `0 <= c` → 改不变式并重生成目标；wit 25/40/50 缺对齐/商事实 → 新增 `out_off`。
4. 非空性见证 >300 s：`repeat split` 拆开 `ib_rows_ok`，改为 `repeat (first [ exact spatial_ok | exact rows_ok | split ])`。
5. run1 因禁词扫描误伤失败（见上）；run2 缺 SSE 单元。
6. SSE c0 块：`entail_wit_2` 编译 >15 分钟 → 重写脚本（见上）；`&` 结尾的后台任务随调用结束而死（空日志），改用 `run_in_background`；一次 `logs/ssefull-c0.log` 的"line 314 syntax error"是上一轮残留日志，重新编译后 rc=0。
7. `pkill -f` 误杀自己的 shell 一次；沙箱拒绝含 `$VAR`/`$?`/`$()`的命令，改用脚本文件。均与结论无关。
8. 运行结束后检查：无遗留 coqc/qcp 进程。

## 发现的问题与建议
- 规则工具无新规则需求。
- 没有发现源与 scalar_u2、目标之间的不一致，没有 XNNPACK bug 线索（SSE 与 RVV 在 C-008/C-013/C-014 下对同一规格等价；C-008 反映 SSE u8 的 `XNN_OOB_READS` 越界读，是源的已知允许行为）。
- QCP 线索：F4 段错误（见上）；`entailer!` 的 `nia` 与 `andp_cancel` 在大框架上的性能问题。
- 建议监督者：审核 C-013/C-014 的最终全局编号；确认 `proof/lib/gates.py` 对 `Require … .` 的豁免可接受；确认 SSE 差分只在本机 gcc（x86-64）上做且 NaN 只要求"某个 NaN"。
- 整洁：`proof/coq/IbSse/scripts/`、`proof/coq/IbRvv/scripts/` 是拼进块的开发脚本，check 不使用（IbSse 的 scripts 是 `ssegen.py` 的输入）；开发目录 `dev/`、`scratch/`、`sse/`、`probe/` 不属于门禁，含大量构建物；旧的 `kernel.body.*` 已移到 `scratch/oldbody/`。
- **HVX 一侧（best effort）：** 未做，原因是 E2 主体（SSE↔RVV）全部验证耗时极长（机器负载很高）；下一步可参照 RVV 的结构，用 HVX 的 `Q6_Vw_*`/`Q6_Vqf32_*` intrinsic 在 `shim/hvx/` 建共享合同库；HVX qf32/IEEE sf 指令 QEMU 11.1.3 未实现，差分只能用 QEMU 7.2（v67）。
