完成:c20 f32-vsub 去掉“无 NaN”条件(C-017b),任意输入(含 NaN、Inf、Inf−Inf)下 A(NEON)与 Bopt(RVV) 在原观察关系(数值相等或双方 NaN)下等价,VLEN 128/256/512 整核门禁 rc=0。没有发现“一边 NaN 一边数值”或非 NaN 数值不同的输入。

# n20 f32-vsub 报告(2026-12-21)

## 最终门禁

```
flock /scratch/meridian/88/tools/lean/build/nanfree-20261221/shared/gate.lock python3 pkg/proof/check.py --jobs 32 \
  --run-dir /scratch/meridian/88/tools/lean/build/nanfree-20261221/n20-f32-vsub/work/gate1 \
  --repo-root /scratch/meridian/88/tools/lean
```
- rc=0,`passed=true, partial=false, whole_kernel_verified=true`,650 s,347 条顶层命令,最大子进程 RSS 2.0 GiB。运行目录 `work/gate1/`(从空目录),日志 `work/logs/gate1.log`,`gate1/status.json` 记录完整命令行。
- 义务数 **261,与原包相同**(NEON 60 + 三种 VLEN 各 RVV 46 + 组合 21):VC 数没变,因为只替换了谓词,没有改变程序结构。全部 VC_Correct 闭合,`Print Assumptions` 经白名单检查。
- `Print Assumptions`(neon / spec512 / numerical 三份日志):只有 ClassicalDedekindReals.sig_forall_dec/sig_not_dec、Classical_Prop.classic、FunctionalExtensionality.functional_extensionality_dep、PropExtensionality(部分)、CNotation.{eval_addr_expr,eval_addr_expr_congr,LE_arrow_field_congr,RE_addr_of_congr,rvalue_expr_equiv,sizeof_*}。**没有 `addr_of_arrow_field_inv`**;`manual/` 与 `coq/` 中无 `Admitted/admit/Axiom/Parameter`。
- B1:`scan_goal.py` 在 neon/rvv128/256/512/spec128/256/512 的 goal 上由门禁执行,全部 `0 VCs with duplicate-address LHS`(如 neon:71 VCs,0;spec512:35 VCs,0)。
- 原版不等价(比特层面)仍由门禁在原版上重放:QEMU **7.2 与 11.1.3 两套都保留**(`gate1/difftest/`,16 组),`originals_bit_equivalent=False`,各 RVV 对 NEON 31849 个逐位差异,**非 NaN 输出差异 0**;原版/lowering 逐位一致。反例 batch=4, A[0]=0x7fc01234, B[0]=0x3f800000:NEON 0x7fc01234,RVV 0x7fc00000(双方 NaN,仅 payload 不同,观察关系下相等)。
- intrinsic 差分重跑:22 份模型检查通过,2 个负对照被拒。合同逐字比较与变异检查通过。
- 非空见证(`Witness.v`,进 numerical-assumptions 审计):`spec_witness`——X[0]=0x7fc01234(NaN)、Y[0]=1.0,`isnan(X[0])=true`,长度、`vsl_ok`、对齐前置成立,`outputs_related` 成立;`spec_witness_inf`——Inf−Inf 得 NaN。

## spec.c 前后对照

前(c20 原包):
```
Require batch > 0 && batch % 4 == 0 && ... && vsl_ok(E1_RVV_MAXVL, vf) && sub_ok(batch / 4, X, Y) && full(input_a..)*full(input_b..)*undef_full(out_neon)*undef_full(out_rvv)
Ensure __return == 1 && outputs_related(n, sub_values(n,X,Y), sub_values(n,X,Y)) && ... full(out_neon, n, sub_values(n,X,Y)) * full(out_rvv, n, sub_values(n,X,Y))
```
其中 `sub_ok` = 长度(n+3) ∧ 活动 lane 输入与差都不是 NaN(C-017b)。

后:
```
Require batch > 0 && batch % 4 == 0 && input_a != 0 && input_b != 0 && out_neon != 0 && out_rvv != 0 &&
  vsl_ok(E1_RVV_MAXVL, vf) && Zlength(X) == batch / 4 + 3 && Zlength(Y) == batch / 4 + 3 &&
  full(input_a, n+3, X) * full(input_b, n+3, Y) * undef_full(out_neon, n) * undef_full(out_rvv, n)
Ensure exists (L R : list fp32), __return == 1 && outputs_related(batch@pre / 4, L, R) &&
  full(input_a@pre, n+3, X) * full(input_b@pre, n+3, Y) * full(out_neon@pre, n, L) * full(out_rvv@pre, n, R)
```
Require 里只剩长度、指针非空、缓冲区布局(含尾部 3 个可读格子)、`vsl_ok`;C-018 由三块缓冲区的分离星积表达(与原包相同)。L、R 就是两个输出缓冲区的真实内容。`outputs_related` 与 `observed`(`fp32_eq` 或双方 NaN)保持原定义,`compare_outputs` 仍真实调用并证明返回 1(`comparison_result_related`)。回调合同:test_neon 的 Ensure 变为 `exists L, sub_related(n, X, Y, L) && ...full(output, n, L)`;test_rvv 的 Ensure 不变(精确列表 `sub_values`),Require 里 `sub_ok` 换成两个 `Zlength`。循环不变式同理(NEON:`exists k L, ... sub_related(k,X,Y,L) && full(output@pre,k,L) * undef_full(...)`)。

## 新增/修改的引理(`pkg/proof/coq/`)

- `Model.v`:删 `sub_ok`;新增 `sub_rel_at k n X Y B`(偏移 k 的片段关系)、`sub_related n X Y L`(每个 lane 与精确 `rv_fsub` 值 `nan_eqv`)、`sub_related_zero`、`sub_related_app`。
- `Arithmetic.v`(重写):`fp32_sub_nan_l`/`fp32_sub_nan_r`(NaN 在任一操作数位置传播)、`isnan_equiv`、**`neon_sub_qcp`**(`nan_eqv (nl_fsub x y) (bits32 (fp32_sub (of32 x) (of32 y)))`,覆盖 SNaN 静默化、先 op1 后 op2 的处理、无效运算默认 NaN;仿 c22 `neon_mul_qcp`,减法不可交换,所以只有一种操作数顺序,没有 `_rel`)、`nl_sub_range`、`nl_sub_nan_eqv`(与 `rv_fsub` 的 nan_eqv)、`neon_sub_lane`(不再要 `sub_ok`/`total`)。
- `Blocks.v`:`neon_store_slice` 改为得出 `sub_rel_at (k+l) n X Y (sublist l (l+n) (n_vst1q_f32 R))`;新增 `join_rel_block`(把已有输出前缀 L 与新片段 B 合并成 `L++B`)。`rvv_sub_block`、`join_sub_block`(RVV 侧精确列表)不变。
- `Observation.v`:新增 `isnan_equiv_obs`、**`nan_eqv_observed`**(`nan_eqv (bits32 x) (bits32 y) -> observed x y`)、**`related_outputs`**(`sub_related n X Y L -> outputs_related n L (sub_values n X Y)`)。`observed` 与 `outputs_related` 定义未改。
- `Witness.v`:含 NaN 与 Inf−Inf 的见证,见上。`Counterexample.v`、`MemoryExtra.v`、`SpecMemory.v` 未改。
- 生成器:`gen_neon.py`、`gen_rvv.py`、`gen_spec.py`、`spec.c`(规格如上);`proof/manual/` 改动 13 个文件:`test_neon_entail_wit_1/2`、`test_neon_return_wit_1/2/3/5`、`test_rvv_entail_wit_2`、`test_rvv_return_wit_1`、`equivalent_return_wit_1`、`equivalent_partial_solve_wit_3(_pure)`(其余 VC 的证明原样沿用)。
- `check.py`:结论文字更新;numerical-assumptions 审计常量增加新引理与 `spec_witness_inf`;环境适配见 `ENV-NOTES.md`(`--arm-root`、`--qemu72-dir`、`--frontends-only`、armx 覆盖目录、armtools 哈希校验)。`README.zh-CN.md` 去掉 C-017b;`ledger.json` 的 `conditions` 由 `[C-017b, C-018]` 改为 `[C-018]`。
- 未改:`impl/`(原版,blob 哈希门禁通过)、规则工具、统一 intrinsic 库 v1.7.4、合同。没有新增公理、条件、shim、C 修复。

## 失败与重试

- 开发阶段:`repin_ledger.py` 第一次因 12 个 `.aux` 缓存条目缺失而失败(见 ENV-NOTES,已处理);`neon_entail_wit_2` 的两次试写(`all: try` 把 `apply derivable1_refl` 当成功留下悬空目标,改成按子目标顺序的 bullet);`return_wit_1/2/3` 第一次用 `_` 作 `fsep_apply` 的片段参数推不出,改成显式写出片段。其余 VC 一次通过。
- 完整门禁只跑了 1 次,首次通过(此前只做了 `--models-only` 与两次 `--frontends-only` 开发检查,以及 `tools/vc.py` 的逐 VC 编译)。无 OOM,无证明同一处连续失败 6 次。

## 备注

- 工具:`tools/vc.py`(开发时逐个编译 VC)、`tools/bm.sh`、`tools/cq.sh`、`tools/repin_ledger.py`(n21 版加 `.aux`,并跳过 `-static` 的 armtools 根校验),均为开发辅助,不属于门禁。
- 减法的 NaN 行为:RVV 的 NaN 结果是规范 NaN 0x7fc00000;NEON 返回传播的输入 NaN(静默化,保留 payload)或默认 NaN。两者只在 NaN payload 上不同,已由 `neon_sub_qcp`+`fp32_sub_nan_eqv` 形式化为 `nan_eqv`,没有任何输入使一边为 NaN 另一边为数值。
