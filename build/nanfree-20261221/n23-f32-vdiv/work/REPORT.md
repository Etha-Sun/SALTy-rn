完成(去掉 C-017b 的版本:完整门禁 rc=0,一次通过)

# c23 f32-vdiv:去掉"无 NaN"条件(n23)

## 结论

对任意输入(含 NaN、Inf、0/0、Inf/Inf、x/0、次正规数)证明了 A(NEON)== Bopt(RVV)(观察关系不变:数值相等,或两边都是 NaN),VLEN 128/256/512。`spec.c` 的 Require 只剩长度、指针非空、缓冲区布局(含 n+3 尾部可读格子)、`vsl_ok` 和 C-018;没有任何关于 NaN、有限值、非零除数的条件。没有发现"一边 NaN 一边数值"或非 NaN 数值不同的真实输入(差分里这类 lane 数为 0),所以没有反例需要上报。

## 最终门禁

- 命令(在 `pkg/` 下,持 `shared/gate.lock`):
  `flock /scratch/meridian/88/tools/lean/build/nanfree-20261221/shared/gate.lock python3 proof/check.py --jobs 32 --run-dir ../final-run1 --repo-root /scratch/meridian/88/tools/lean`
- **rc=0**,`passed=true`,`partial=false`,`whole_kernel_verified=true`,耗时 826.8 s。运行目录:`work/final-run1/`(从空目录开始);`final-run1/status.json` 记录完整命令行(无 `--update*` 开关)和 420 条子命令;日志 `work/logs/final1.log`。**只跑了一次完整门禁**(之前在锁队列里等了约 1 小时,其间没有重复启动)。
- 义务数:NEON 60 + RVV 71×3 + spec 21×3 = **336**,与原包相同;每组都通过 `VC_Correct` 与 `Print Assumptions` 白名单检查。
- 门禁(`status.json` 的 `gates`):`identity`、`no_nan_condition_in_require`(新增)、`numeric_and_witness`、`original_counterexample_and_lowering`、各组 `*_complete_body`、`byte_exact_contracts_and_mutations`、`intrinsic_model_difftest`,全为真。
- QEMU:**7.2 和 11.1.3 两个版本都在门禁里**(`difftest/status.json` 的 stats 有 `-72`、`-11` 两套;7.2 二进制来自 `shared/qemu-7.2/`,哈希与原 ledger 一致,记在 ledger `qemu72_sha256`)。
- 原版 NEON/RVV 差分(`final-run1/difftest/status.json`):每组 97,152 个 lane;RVV 三个 VLEN 与 NEON 有 31,345 个 lane 比特不同,**全部是"双方都是 NaN"**,`non_nan_output_differences = 0`;原版/改写版逐位相同(含 NaN)。最小反例 batch=4,A[0]=0x7fc01234、B[0]=1.0:NEON 0x7fc01234,RVV 0x7fc00000(原版在比特层面仍不等价,结论保留)。
- C 级输入覆盖(新增断言,`input_coverage`):含 NaN 输入的 lane 31,345;NaN 输入→NaN 输出 31,345;非 NaN 输入→NaN 输出(0/0 与 Inf/Inf)1,066;0/0 498;Inf/Inf 568;有限数/0 共 3,365,结果全为 Inf。
- intrinsic 差分:22 个模型文件通过,2 个负对照被拒绝。
- B1 扫描:门禁内对每个 goal 文件调用包内 `tools/scan_goal.py`:neon 71 VC / rvv512 113 VC / spec128 35 VC 等均为 "0 VCs with duplicate-address LHS"(各单元日志 `final-run1/*-b1.log`)。NEON 单元用 `--isa neon --preprocessed --config config-neon-xc.json`(规则工具 v1.18 的包内副本,哈希钉在 ledger)。
- `Print Assumptions`:各组最终定理和数值引理(`neon_div_qcp`、`neon_div_lane`、`neon_store_piece`、`rvv_div_block`、`div_related_outputs`、`div_related_app`、`spec_witness`、`original_nan_lane_difference`)只出现白名单里的公理(经典逻辑 `classic`、`functional_extensionality_dep`、`propositional_extensionality`、`sig_not_dec`、`sig_forall_dec`;QCP 的 `sizeof_*`、`eval_addr_expr`、几条 congruence 公理)。**`addr_of_arrow_field_inv` 没有出现**(白名单文件里只在"禁用"注释中提到)。没有 `Admitted`、`Axiom`、`Parameter`。
- 非空见证:`Witness.spec_witness` 的输入含 NaN(A[0]=0x7fc01234,B[0]=1.0,尾部 3 格为读到的 0 / 1.0),并且证明 `div_values = [0x7fc00000]`、NEON 输出 0x7fc01234 满足 `div_related`、`outputs_related [0x7fc01234] [0x7fc00000]`(比特不同但同为 NaN)。C 执行侧见上面的 `input_coverage`。

## spec.c 前后对照

原包(`e1-codex-20261111/c23-f32-vdiv/work/pkg/spec.c`):

```
 * [VEKTO-C-017b] Active inputs and quotients contain no NaN; no source changes.
 Require ... && vsl_ok(E1_RVV_MAXVL, vf) && div_ok(batch / 4, X, Y) && ...
 Ensure __return == 1 && outputs_related(batch@pre / 4,
   div_values(batch@pre / 4, X, Y), div_values(batch@pre / 4, X, Y)) &&
   ... full(out_neon@pre, batch@pre / 4, div_values(...)) * full(out_rvv@pre, batch@pre / 4, div_values(...))
```

现在:

```
 * No NaN, finiteness, sign or non-zero-divisor condition on the inputs ...
 Require ... && vsl_ok(E1_RVV_MAXVL, vf) && div_len(batch / 4, X, Y) && ...
 Ensure exists (L : list fp32) (R : list fp32), __return == 1 && outputs_related(batch@pre / 4, L, R) &&
   ... full(out_neon@pre, batch@pre / 4, L) * full(out_rvv@pre, batch@pre / 4, R)
```

- `div_ok` 拆开:长度部分 `div_len n X Y := Zlength X = n+3 /\ Zlength Y = n+3` 保留,三条 NaN 条件(两个输入非 NaN、商非 NaN)全部删除。
- `outputs_related` 的定义(数值相等,或两边都是 NaN)和 `compare_outputs` 未动。`compare_outputs` 仍被真实调用,其 VC 证明返回 1。
- L、R 就是两个输出缓冲区的真实内容。

## 修改的模型与引理

- `Model.v`:`div_ok` → `div_len`(仅长度);新增 `div_related n X Y L`(L 逐 lane 与精确 RVV 商 `rv_fdiv` 做 `nan_eqv`);引理 `div_related_zero`、`div_values_related`、`div_related_app`。`div_values`(RVV 精确列表)不变。
- `Arithmetic.v`:删去 `div_lane_bridge`(依赖无 NaN);新增 `fp32_div_nan_l/r`、`neon_div_qcp`(`nl_fdiv` 与 QCP `fp32_div` 对任意输入 `nan_eqv`,除法不可交换,没有用交换律)、`nl_div_range`;`neon_div_lane` 改为结论 `nan_eqv (bits32 (of32 (lane j R))) (rv_fdiv X[k+j] Y[k+j])`,去掉了 `total`、`div_ok` 假设。
- `Blocks.v`:`neon_store_slice` → `neon_store_piece`(把一块 NEON 存储的若干 lane 追加到 `div_related` 前缀);`join_div_block`(NEON,任意列表前缀拼接);保留旧的 `join_div_values`(RVV,前缀精确等于 `div_values`);`rvv_div_block` 不变。
- `Observation.v`:新增 `nan_eqv_observed`、`div_related_outputs`(NEON 的 L 与 RVV 的 `div_values` 满足原观察关系 `outputs_related`)。
- `Witness.v`:非空见证的输入改为含 NaN:`A[0]=0x7fc01234`(带 payload 的 quiet NaN)、`B[0]=1.0`;证明 `div_len`、`isnan32`、`div_values = [0x7fc00000]`、NEON 的 `0x7fc01234` 满足 `div_related`,且 `outputs_related [0x7fc01234] [0x7fc00000]`(比特不同、都是 NaN)。
- `Counterexample.v` 未动(原版逐位不等价的模型层反例)。
- 注解生成器:`gen_neon.py`(NEON 合同 Require `div_len`,Ensure `exists L, div_related(...) && ... full(output, n, L)`;循环不变式 `exists k L` 携带 `div_related(k, X, Y, L)`);`gen_spec.py`(Extern 增加 `div_related`);`gen_rvv.py` 只有 `div_ok`→`div_len` 的改名(RVV 的后置条件本来就是精确列表)。
- 手写证明(`proof/manual/*.v.inc`):RVV 一侧只做了机械替换(`div_ok`→`div_len`,`destruct ... [HX [HY Hok]]`→`[HX HY]`,`join_div_block`→`join_div_values`);NEON 的 entail_wit_1/2、return_wit_1/2/3/5 与 spec 的 equivalent_return_wit_1、partial_solve_wit_3(_pure) 重写。
- 义务数量不变:NEON 60、RVV 71×3、spec 21×3,共 336。

## 门禁与环境改动

见 `ENV-NOTES.md`。

## 失败与重试

- 环境:第一次 `repin_ledger.py` 失败(原 ledger 里 12 个 `.aux` 隐藏文件在原包目录里不存在),见 ENV-NOTES;复制了脚本,把 `.aux` 与 `.lia.cache` 一并丢弃后成功。
- 证明:第一次生成目标后,NEON 的 6 个义务(entail_wit_1/2、return_wit_1/2/3/5)和 spec 的 3 个义务(equivalent_return_wit_1、partial_solve_wit_3_pure/3)、RVV 的 4 个义务(entail_wit_2/3_1/4_1/4_2)因接口变化失败,逐个改写后通过;其中 return_wit_1/2/3 一次因为 `join_div_block` 的 `_` 占位无法推断失败,改成显式列表;spec 的 partial_solve_wit_3 一次因 `match` 里写了变量名 `L` 失败(`pre_process` 后名字不同),改成通配。这些都在开发环境里解决,没有进入门禁。
- 完整门禁没有重试。
- 其它:开发期单独跑过一次 `difftest/intrinsics.py`,第一次因为我给的 PROOF 目录是空的(它需要 `coq/VektoRvv/DiffLib.v` 目录)失败,换成已有 `coq/` 的 `dev/gen1` 后通过;这只是开发期脚本调用错误,与门禁无关。
- 没有 QCP 缺陷、没有 OOM、没有残留进程。

## 给监督者的备注

- 本包保持 `div_ok` 谓词的拆分:`div_len`(长度)留在 `spec.c`,不再有 NaN 部分。如果监督者想要保留旧名字,只需把 `div_len` 改回 `div_ok`,没有别的影响。
- 保留了原包 `compare_outputs` 的真实比较器;`equivalent` 的返回值 1 来自对该比较器的证明(`comparison_result_related`),不是常量。
- 我没有证更强的 `nan_eqv` 版本作为 `equivalent` 的后置条件;`equivalent` 的后置条件是原观察关系。NEON 一侧在内部(`div_related`)使用了 `nan_eqv`(比特相同或同为 NaN)。
- 工具/模型:统一库 v1.7.4、规则工具包内副本、QCP/StrategyCheck/coqc 均未改;环境改动见 ENV-NOTES.md。
