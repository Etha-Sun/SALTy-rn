完成:f32-vlrelu 去掉"无 NaN"条件,对任意 slope 与任意输入(含 NaN、Inf、带符号零),NEON 与 RVV(VLEN 128/256/512)的输出在 R-000 下相同,完整门禁 rc=0,没有发现"一边 NaN、一边数值"或非 NaN 数值不同的输入。

# c27 f32-vlrelu(nanfree,2026-12-21)

## 最终门禁

```
flock /scratch/meridian/88/tools/lean/build/nanfree-20261221/shared/gate.lock \
  python3 pkg/proof/check.py --jobs 32 --run-dir runs/g1 --repo-root /scratch/meridian/88/tools/lean
```
(从 `work/` 运行;包内路径 `proof/check.py`。)

- rc=0,`status.json`:`passed=true, partial=false, whole_kernel_verified=true`,648 s,argv 完整记录(无 `--update*` 开关)。运行目录 `work/runs/g1/`,日志 `work/logs/gate-g1.log`。
- 义务数 **379**:NEON 64;RVV 84×3(VLEN 128/256/512);spec 21×3。原包是 331(NEON 64、RVV 84×3、spec 5×3);spec 单元从 5 变 21,是因为 `equivalent` 现在真的调用 C 比较器 `compare_outputs`(+16 项,含它的循环不变式、读写资源和返回值义务),总数 +48。每个单元 `body_verified=true`,`unknown_assumptions=[]`。
- 完整门禁只跑了 **1 次**(g1),一次通过。之前只做过 `--stage front`/`--stage proofs` 的开发运行(jobs 6)。
- 门禁各项:包/冻结源/库/规则工具哈希 + 外部工具哈希(含 `armtools_sha256`、`qemu72_sha256`);全部 QCP 前端、B1 扫描、合同与证明函数体时的合同逐字比较及变异拒绝、规则工具改写;7 个单元全部证明并做 `Print Assumptions` 白名单审计;原版/改写版 native 差分 + 原版反例重放(**QEMU 7.2 与 11.1.3 两个版本都跑,输出逐字节一致**,`status.json` 里 `qemu_versions=['72','11']`,门禁断言);7 组前置条件内存见证。
- 运行后核对:包内所有钉住文件哈希不变,没有新增运行缓存。
- B1 扫描(`tools/scan_goal.py`,门禁内对每个 goal 文件自动运行):NEON 单元 73 个 VC、274 个 LHS 点对点原子,0 个重复地址 LHS;其余单元同样为 0(日志 `runs/g1/*-b1.log`)。

## spec.c 前后对照

原:`void equivalent`,Require 含 `lrelu_ok(batch/4,c,X)`(长度 + slope 非 NaN + 每个活动 lane 与乘积非 NaN);Ensure 说两个输出缓冲区都等于同一个精确列表 `lrelu_values(c, X)`。

新(完整文本见 `pkg/spec.c`):
- `int equivalent(...)`;Require 只留:`0 < batch && batch <= 2^64-1 && batch % 4 == 0`、指针非空、`vsl_ok(E1_RVV_MAXVL, vf)`、`Zlength(X) == batch/4`、slope 单元、输入 `full(input, n, X) * undef_full(input+n, 3)`(NEON 尾部多读的 3 个格子)、两个输出缓冲区 `undef_full`。资源分离即 C-018。**没有任何关于 NaN、有限值、符号的条件。**
- 调用:`test_neon`、`test_rvv`(合同逐字等于各自证明函数体时的合同),再 `return compare_outputs(out_neon, out_rvv, batch / 4);`。
- Ensure:`exists L R, __return == 1 && outputs_related(batch@pre/4, L, R) && ... full(out_neon@pre, n, L) * full(out_rvv@pre, n, R)`。L、R 就是两个输出缓冲区的真实内容。
- 观察关系 R-000(`spec/Observation.v` 的 `observed`:`fp32_eq` 或两边都是 NaN)与 c21 包一致,未放宽。证明走更强的 `nan_eqv`(比特相同或同为 NaN),再由 `nan_eqv_observed` 推出。
- **比较器是新增的。** 原 c27 的 `spec.c` 没有 `compare_outputs`,也没有 `outputs_related`(原规格是"两个输出都等于同一个精确列表",NEON 的 `vmulq` 合同是关系,去掉 NaN 条件后这个形式不再成立)。我按公共说明和 c21 包的写法加入 `spec/compare.c`(c21 的同一个 C 函数,含 `x[i]==y[i] || (x[i]!=x[i] && y[i]!=y[i])`),并证明返回 1(见下)。**没有**改成 `return 1`。注意样板 c22 本身是 `return 1`,而公共说明明确要求调用比较器,所以我按后者做;如果监督者认为不应新增,可以退回成 c22 的写法,证明不受影响。

NEON 单元与 RVV 单元:
- RVV:后置条件仍是精确列表 `lrelu_values(c, sublist(0, n, X))`,只是把 `lrelu_ok` 换成 `Zlength(X) == batch/4`。证明脚手架基本不变(重叠尾块的"先写、忘记、再写"资源证明不依赖值,因此无需一致性假设)。
- NEON:后置条件改为 `exists L, lrelu_related(n, c, X, L) && ... full(output, n, L)`;循环不变量 `exists k L`,`lrelu_related(k, c, X, L) && full(output@pre, k, L)`。

## 修改清单(理由)

| 文件 | 修改 | 理由 |
|---|---|---|
| `spec/Model.v` | 删 `lrelu_ok`;加 `lrelu_related`、`lrelu_related_zero`、`lrelu_related_prefix` | NEON 逐 lane `nan_eqv` 于 RVV 的值 |
| `spec/Numeric.v` | 删 `nonnan_nan_eqv_eq`/`rv_mul_qcp`/`neon_mul_qcp`/`neon_mul_swap_qcp`/`mul_rel_lane`/`neon_lrelu_result_lane`/`neon_lrelu_prefix`(都带 NaN 假设);加 `nl_mul_range`、`fp32_mul_nan_l/r`、`isnan_equiv`、`neon_mul_nan`(NEON 乘法与 fp32 乘法 `nan_eqv`,取自 c22)、`lane_mul_val`、`lane_mul_nan`(`vmulq` 关系两种操作数顺序都处理) | 去掉所有 NaN 假设 |
| `spec/Neon.v` | 删 `neon_loaded_lane`/`neon_loaded_prefix` 旧版;加 `neon_loaded_lane`(`nan_eqv`)、`neon_out`、`neon_loaded_related_ext`、`neon_store_{low1,low2,three,four}_out`、`neon_store_four`、`lrelu_related_outputs` | 循环不变量携带 related;桥接到 `outputs_related` |
| `spec/Observation.v`(新) | c21 的 `observed`/`outputs_related`/`prefix_related`/`comparison_result` 及引理 + `nan_eqv_observed` | R-000 与比较器 |
| `spec/CompareMemory.v`(新)、`spec/compare.c`(新) | c21 的 `expose_read`/`restore_read` 与 `compare_outputs` | 比较器 |
| `proof/gen_units.py` | 用 `Zlength(X)==...` 替换 `lrelu_ok`;NEON 的 Ensure/Inv 改 `exists L`/`lrelu_related` | 规格 |
| `proof/gen_spec.py`、`spec.c` | 见上 | 规格 |
| `proof/strategies/c27_compare_array.*`(新) | c21 的比较器数组策略(`full`↔`missing_i`↔`seg`),命名空间 C14Strategies,策略正确性已证 | 比较器 |
| `proof/manual/*.inc` | NEON:`entail_wit_1/2`、`return_wit_1/2/3/5` 重写(`Exists L_2 ++ ...`);RVV:4 个 inc 里不再使用 `lrelu_ok`(`Zlength X = n` 由 `lia` 得到);spec:`return_wit_1`、`partial_solve_wit_3/_pure` 新写;`compare_outputs_*` 8 个取自 c21 | 证明 |
| `proof/witness*` | 见证改为 slope=`0x7fc00001`(NaN)、输入 lane=`0xffc12345`(负 NaN,走乘法分支);去掉 `lrelu_ok` 见证;新增 `kernel_pre_witness_has_nan` | 公共说明第 5 条 |
| `proof/check.py`、`proof/contract_gate.py`、`proof/try_vcs.py`、`proof/compile_base.py` | 环境适配(`--repo-root`/`--arm-root`/`--qemu72-dir`,toolroot 符号链接根);比较器策略的生成与编译;`contract_gate` 接受 `int equivalent` 且要求 `compare_outputs` 带函数体并被 `equivalent` 调用;spec 单元导入 `Neon`/`CompareMemory`;结论文字去掉 C-017b | 见 `ENV-NOTES.md` |
| `difftest/run.py`、`difftest/witness.py` | QEMU 7.2 + 11.1.3 各跑一遍并断言逐字节一致 | 公共说明:两个版本都保留 |
| `ledger.json` | `conditions=['C-018']`,`removed_conditions` 记录 C-017b;`armtools_sha256`、`qemu72_sha256`;`acceptance` 更新 | |
| `README.zh-CN.md` | 同步 | |

没有新增 shim、没有新增 intrinsic 合同(统一库 v1.7.4 原样,`contracts/` 一个字节没动)、没有新增条件、规则工具没动、`impl/` 没动(sha256 在 ledger `frozen_sources_sha256`,门禁校验)。

## 关键引理

- `lane_mul_nan`:`n_vmulq_f32_rel A B R` 且 lane 值给定,则 `lane j R` 在 32 位范围内且与 `rv_fmul` `nan_eqv`(`vmulq` 合同允许两种操作数顺序,两种都证)。
- `neon_loaded_lane`:NEON 一个 lane 的结果(掩码选择乘积或原值)与 `lrelu_lane c x` 的比特 `nan_eqv`。选中 x 的 lane 比特相同(包含 x 本身是 NaN 的情况,NaN 比特原样输出);乘积 lane 双方都是 NaN 时可以不同。
- `neon_loaded_related_ext`/`neon_store_four`:`lrelu_related idx` 扩展 `r≤4` 个 lane。
- `lrelu_related_outputs`:`lrelu_related n c X L` ⇒ `outputs_related n L (lrelu_values c (sublist 0 n X))`。
- `nan_eqv_observed`、`comparison_result_related`:比较器返回 1。

## Print Assumptions

7 个单元的每个义务和每条策略都做了审计(`runs/g1/*-proofs/assumptions.log`),`unknown_assumptions=[]`。出现的公理全部在白名单:`Classical_Prop.classic`、`ClassicalDedekindReals.sig_not_dec/sig_forall_dec`、`FunctionalExtensionality.functional_extensionality_dep`、`PropExtensionality.propositional_extensionality`、`CNotation.sizeof_*_type`、`eval_addr_expr(_congr)`、`LE_arrow_field_congr`、`RE_addr_of_congr`、`Snaive_C_Rules64.eval_addr`、`addr_of_arrow_field`、`addr_of_LE_var_not_zero`、`rvalue_expr_equiv`。没有 `Admitted`/`Axiom`/`Parameter`,**没有 `addr_of_arrow_field_inv`**(门禁 grep 断言为 0)。没有新增公理,也没有战术级 timeout。

## 非空性

`runs/g1/witness/`:七个单元各有一个具体内存见证,**输入含 NaN**:slope=`0x7fc00001`,输入 lane=`0xffc12345`,各自 `Print Assumptions` 白名单通过。(slope 单元地址沿用 W02 的显式抽象 `ps`;见 README。)

## 原版反例(仍保留为主结果)

输入位 `ffc12345`、slope=`0x3e800000`、batch=4:NEON 输出 `ffc12345`,RVV VLEN 128/256/512 输出 `7fc00000`,QEMU 7.2 与 11.1.3 都复现(`runs/g1/counterexample/status.json`)。差分:每个 VLEN 20,500 次调用、1,131,080 个比特差异,**全部是双方均为 NaN,`mismatches_other_than_both_nan=0`**(含 slope=0 的 NaN×0、slope 为 NaN/Inf 的情形);没有发现 NaN 与数值混合或数值不同的输入,没有需要按 L1 处理的新反例。

## 失败与重试

- 开发中失败后修复(都不是门禁失败):原 ledger 里钉了一个原包里并不存在的 `contracts/rvv/__pycache__/gen_v174.cpython-313.pyc`(原包上也过不了身份检查),已删条目并记入 ENV-NOTES;`contract_gate` 原来只认 `void equivalent`;NEON 的 6 个手写 inc 在新 NEON 后置条件下重写(变量名 `L0`、`vgen` 作用域等小问题各改一次);spec 的 3 个 inc 一次改一轮。没有对同一处连续失败 6 次的情况。
- 第一次尝试用 `nohup`/`chmod`,被沙箱拒绝(没有影响);改用后台任务。
- 完整门禁 1 次(g1)通过,排队等锁约 40 分钟,运行 648 s。

## 说明与遗留

- **QEMU 7.2**:开发初期 7.2 尚未就位,当时只用 `--stage front/proofs`(不涉及 7.2)。完整门禁在 `shared/QEMU72-READY` 出现后才运行,7.2 与 11.1.3 两个版本都在 g1 里跑过并比对。
- **intrinsic 差分测试**:c27 包本来就不在 `check.py` 里重跑 intrinsic 差分(沿用原包的做法,统一库 v1.7.4 以哈希钉住,`contracts/` 内带其差分测试脚本与结果)。本任务没有改动这一部分;如果监督者要把"门禁内重跑 intrinsic 差分"也补到 c27,需要另行安排。
- `ledger.json` 的 `acceptance` 块是在 g1 通过后写入的(ledger 不自钉),其余内容就是门禁校验过的版本。
- `work/dev/`、`work/logs/` 是开发产物,`work/runs/g1` 是最终运行;`pkg/` 是交付物。`tools/` 里是我的开发脚本(`repin_c27.py` 重新钉住、`dev-*.sh`、`gate.sh`),不在包内。
