完成:c19 f32-vadd 去掉"无 NaN"条件,对任意输入(含 NaN、Inf、Inf+(-Inf)、次正规数、±0)证明 A(NEON) 与 Bopt(RVV) 观察等价(数值相等或同为 NaN),VLEN 128/256/512;完整门禁 rc=0,273 个义务全部闭合;没有发现"一边 NaN、一边数值"或非 NaN 数值不同的输入。

# 最终门禁

- 命令(在 `work/` 下,持 `shared/gate.lock`):
  `flock /scratch/meridian/88/tools/lean/build/nanfree-20261221/shared/gate.lock python3 pkg/proof/check.py --jobs 32 --run-dir gate-run1 --repo-root /scratch/meridian/88/tools/lean`
- rc=0,`passed=true`、`partial=false`、`whole_kernel_verified=true`,耗时 772 s(不含等锁)。运行目录 `work/gate-run1/`(从空目录开始),完整命令行记在 `gate-run1/status.json` 的 `argv`,总日志 `logs/gate1.log`。无 `--update*` 一类开关。
- 义务数:NEON 60 + RVV 50×3 + 比较器/组合 21×3 = **273**,与原包相同(未变,因此 `check.py` 里的计数没改)。每个 VLEN 的每个义务都通过 VC_Correct 与 Print Assumptions 白名单。
- 其他门禁(均为 true):identity(包内全部钉住文件(`package_sha256`)、外部工具、armtools、`qemu72_sha256`、系统工具哈希)、numeric_and_witness、original_counterexample_and_lowering、byte_exact_contracts_and_mutations、intrinsic_model_difftest(19 个模型文件,2 个负对照被拒绝)。
- B1 扫描(`tools/scan_goal.py`,命令 `python3 pkg/tools/scan_goal.py <七个 flat_goal.v>`):365 VC,0 个重复地址 LHS。门禁内每个单元也各跑一次(`*-b1.log`)。
- 原版不等价仍在门禁里重放:`difftest/status.json`:`originals_bit_equivalent=false`,每个 RVV 场景 31849 个逐位差异(97152 个 lane),**非 NaN 输出差异 0**(即不存在"一边 NaN 一边数值"或数值不同);NEON 与 RVV、原版与生成版在 QEMU **7.2 与 11.1.3 两个版本**下逐位一致。
- 没有 `Admitted/admit/Axiom/Parameter`,没有 `addr_of_arrow_field_inv`(已 grep 包内 proof/spec/contracts,且各 Print Assumptions 输出中不出现)。

# `spec.c` 前后对照

```
- * [VEKTO-C-017b] Active inputs and sums contain no NaN; no source changes.
+ * No condition on the float values: NaN (any payload), Inf, 0/0-type invalid operations, subnormals
+ * and signed zeros are all allowed; no source changes. Observation: numeric equality or both NaN.
- ... && vsl_ok(E1_RVV_MAXVL, vf) && add_ok(batch / 4, X, Y) &&
+ ... && vsl_ok(E1_RVV_MAXVL, vf) && add_len_ok(batch / 4, X, Y) &&
- Ensure __return == 1 && outputs_related(batch@pre / 4,
-   add_values(batch@pre / 4, X, Y), add_values(batch@pre / 4, X, Y)) && ...
-   FloatArray::full(out_neon@pre, batch@pre / 4, add_values(...)) * FloatArray::full(out_rvv@pre, batch@pre / 4, add_values(...))
+ Ensure exists (L : list fp32) (R : list fp32), __return == 1 && outputs_related(batch@pre / 4, L, R) && ...
+   FloatArray::full(out_neon@pre, batch@pre / 4, L) * FloatArray::full(out_rvv@pre, batch@pre / 4, R)
```
- `add_ok`(长度 + 无 NaN)拆开:长度部分保留为 `add_len_ok n X Y := Zlength X = n+3 ∧ Zlength Y = n+3`(尾部可读格子),NaN 部分整体删除。Require 里剩下:长度、指针非空、`vsl_ok`、缓冲区布局(输入 `FloatArray::full(…, n+3, …)`)、C-018(缓冲区互不重叠,由 `*` 分离表达)。没有任何"无 NaN/有限值/非负"条件。
- 旧后置条件 `outputs_related(add_values, add_values)` 是平凡的(同一个列表自比);新后置条件的 L、R 是两个输出缓冲区的真实内容。
- **观察关系未改**:`Observation.v` 的 `observed`/`outputs_related`(数值相等,或两边都是 NaN)原样保留;`compare_outputs`(`spec/compare.c`)原样保留,仍真实调用并证明返回 1(由 `add_related_outputs` 得到 `outputs_related`,再经 `comparison_result_related` 得 `__return == 1`)。

# 证明路线(沿用 c22 样板)

- RVV:后置条件本来就是精确列表 `full(output, n, add_values n X Y)`,只是把 Require 与循环不变量里的 `add_ok` 换成 `add_len_ok`,`rvv_add_block` 未动。
- NEON:Ensure 改为 `exists L, add_related(n, X, Y, L) && … full(output, n, L)`;循环不变量加 `exists (L) (k), add_related(k, X, Y, L) && full(output@pre, k, L)`;`add_related n X Y L := Zlength L = n ∧ ∀j<n, nan_eqv (bits32 L[j]) (rv_fadd (bits32 X[j]) (bits32 Y[j]))`(与 RVV 的精确 lane 函数逐 lane `nan_eqv`)。
- 两种操作数顺序:`n_vaddq_f32_rel` 允许 a+b 与 b+a,由 `neon_add_rv`(a+b)与 `neon_add_rv_swap`(b+a,用已有的加法交换律 `qs8_fp32_add_comm`)分别处理。Inf+(-Inf) 的无效运算:NEON 得默认 NaN 0x7fc00000,RVV `rv_fadd` 得 NaN,同属 `nan_eqv`(两者都 isnan32)。
- `observed` 推导:`nan_eqv_observed`(比特相同 → `observed_self`;同为 NaN → 右支)。

# 新增/修改的引理与文件

| 文件 | 内容 |
|---|---|
| `proof/coq/Model.v` | 删 `add_ok`;新增 `add_len_ok`、`add_related`、`add_rel_piece`、引理 `add_related_zero`、`add_related_append`、`add_values_related` |
| `proof/coq/Arithmetic.v` | 删 `add_lane_bridge/swap`(依赖无 NaN);新增 `fp32_add_nan_l/r`、`isnan_equiv`、`nl_add_range`、**`neon_add_qcp`**(NEON 标量 `nl_fadd` 与 fp32 加法对任意 0≤x,y<2^32 `nan_eqv`,处理 sNaN 静音/先 x 后 y/无效运算)、`neon_add_rv`、`neon_add_rv_swap`、重写 `neon_add_lane` |
| `proof/coq/Blocks.v` | 重写 `neon_store_slice`(结论 `add_rel_piece`);新增 `join_rel_block`;RVV 的 `rvv_add_block`/`join_add_block` 不变 |
| `proof/coq/Observation.v` | 新增 `nan_eqv_observed`、`add_related_outputs`(观察关系定义未动) |
| `proof/coq/Witness.v` | 非空性见证改为含 NaN 输入(见下) |
| `proof/gen_neon.py`、`gen_rvv.py`、`gen_spec.py`、`spec.c` | 注解改写(`add_ok`→`add_len_ok`,NEON 加 `add_related`/`exists L`) |
| `proof/manual/*.v.inc`(11 个) | `test_neon_entail_wit_1/2`、`test_neon_return_wit_1/2/3/5`、`test_rvv_entail_wit_2`、`test_rvv_return_wit_2`、`equivalent_return_wit_1`、`equivalent_partial_solve_wit_3`(+`_pure`) |
| `proof/check.py` | 审计常量增加新引理;结论文字去掉 C-017b;新增 `--frontends-only`(开发用)、`--arm-root`、`--qemu72-dir` |
| `README.zh-CN.md`、`ledger.json` | 去掉 C-017b(`conditions=["C-018"]`,`removed_conditions` 记录);新增 `armtools_sha256`、`qemu72_sha256` |

`Print Assumptions`:最终定理(各 VLEN 的 `spec*` 全部 21 个 VC)与新引理的闭包只含标准白名单项(`functional_extensionality_dep`、`classic`、`sig_not_dec/sig_forall_dec`、`propositional_extensionality`、`sizeof_*_type`、`eval_addr_expr`、QCP 的 `eval_addr` 与四条 congruence 公理),没有 `addr_of_arrow_field_inv`(审计由门禁的白名单检查完成,日志 `gate-run1/*assumptions*.log`)。

# 非空性见证(含 NaN 输入)

`Witness.v` `spec_witness`:batch=4(n=1),A=`0x7fc01234`(带 payload 的 qNaN),B=`1.0`;证明 `add_len_ok`、`isnan(A[0])=true`、`vsl_ok`、NEON 输出 `WL=[0x7fc01234]` 满足 `add_related`、RVV 输出 `add_values=[0x7fc00000]`、`WL ≠ add_values`(比特不同)而 `outputs_related 1 WL (add_values …)` 成立。

# 环境重新钉住

见 `ENV-NOTES.md`。`symexec`/`StrategyCheck`/`coqc`/zig/QEMU 11.1.3 哈希与原 ledger 完全相同(`repin_ledger.py` 内断言);`env-exec.sh`、`coq-flags.json`、python3/gcc/timeout/prlimit 的旧值与新值已列出。QEMU 7.2 取自 `shared/qemu-7.2`,哈希与原 ledger 一致(`dce64b2d…`、`3d25c6ec…`),最终门禁同时保留 7.2 与 11.1.3。c19 用统一库 v1.7.3,有 5 个原包目录里已不存在的缓存文件(4 个 `.lia.cache`、1 个 `.pyc`)的条目被删,理由见 ENV-NOTES。

# 失败和重试

- 门禁完整运行 1 次,首次即 rc=0。
- 开发阶段:`vc.py`(开发辅助,不是门禁)首次编译 NEON 单元时用了自己重新编译的 `C19.Model`,与策略库的 `.vo` 不一致("inconsistent assumptions"),改为使用 `--frontends-only` 目录里的同一份编译产物后消除;这是开发脚本问题,不影响门禁。
- 修证明时:返回义务 1/2/3 初版忘了保留 `Zlength X/Y` 的 `destruct`,导致 `lia` 失败,已补;无其他重试。

# 发现与下一步

- 没有发现反例或需要监督者裁定的设计问题。差分测试中唯一的比特差异仍是"双方都是 NaN、比特不同"(payload 与 canonical NaN),在观察关系 R-000 下不是反例。
- 开发辅助脚本放在 `work/devtools/`(不在包内,不属于门禁)。
