结论:完成。c21 f32-vmul 去掉 C-017b 后,对任意输入(含 NaN、Inf、0*Inf)证明 A(NEON)==Bopt(RVV)(观察关系 R-000 不变),VLEN 128/256/512 全部通过,完整门禁 rc=0。没有发现"一边 NaN、一边数值"或非 NaN 数值不同的输入,不触发公共说明第 6 条。

## 更正(监督者复核后):第一次门禁缺 QEMU 7.2,已补并重跑

第一次门禁(`gate1/run`,rc=0)的 `difftest/run.py`、`difftest/intrinsics.py` 删掉了 QEMU 7.2 的配置和"7.2 与 11.1.3 输出相互比对"的断言,这一处不合格,**gate1 不再作为证据**。已从 `shared/qemu-7.2/` 取回两个二进制(哈希与原 ledger 相同:aarch64 dce64b2d…、riscv64 3d25c6ec…),恢复原包配置,**只改路径**:

- `difftest/run.py`、`difftest/intrinsics.py` 与原包 `build/e1-codex-20261111/c21-f32-vmul/work/pkg/difftest/` 的差异仅是工具根路径(`VEKTO_ARM_TOOLS`、`VEKTO_QEMU72` 环境变量代替 `root/research/sol-pipeline-comparison-20261030/tools`);7.2 / 11.1.3 / 7.2 全 1 尾部(`rvv_ta_all_1s`)三份输出及 `72==11` 的断言、NEON 的 `p72==p11` 断言、原版/生成版 7.2 与 11 逐位相等断言全部恢复。
- `check.py` 新增 `--qemu72-root`(默认 `…/nanfree-20261221/shared/qemu-7.2`,门禁命令不变);ledger 新增 `qemu72_sha256`,`check.py` 逐个校验。
- 证明、规格、`spec.c` 一概未动。

**第二次(最终)门禁**:
```
flock /scratch/meridian/88/tools/lean/build/nanfree-20261221/shared/gate.lock \
  python3 pkg/proof/check.py --jobs 32 --run-dir gate2/run --repo-root /scratch/meridian/88/tools/lean
```
rc=0,`passed=true, partial=false, whole_kernel_verified=true`,649 s;运行目录 `work/gate2/run`(空目录起),日志 `logs/gate2.log`;`status.json` 的 `argv` 即上述命令,无 `--update*`。门禁项与 gate1 相同(231 条义务,`VC_Correct`、白名单、B1、合同逐字比较、`no_value_condition_in_require` 全过)。差分:`difftest/status.json` 含 `neon-72/11`、`rvv-{128,256,512}-72/11` 及对应 lowered 共 16 组,`originals_bit_equivalent=false`(原版 NaN 位差异在 7.2 与 11.1.3 上都复现),`non_nan_output_differences=0`,原版与生成版两种 QEMU 下逐位相同;intrinsic 差分 19 个模型文件通过、2 个负对照被拒绝(221 s),其 7.2 命令 20 条。`tool_sha256` 记录了 7.2 两个二进制的哈希。以下"环境"一节中关于"没有 QEMU 7.2 / 证据面缩小"的叙述作废。

## 最终门禁

```
flock /scratch/meridian/88/tools/lean/build/nanfree-20261221/shared/gate.lock \
  python3 pkg/proof/check.py --jobs 32 --run-dir gate1/run --repo-root /scratch/meridian/88/tools/lean
```
(工作目录 `/scratch/meridian/88/tools/lean/build/nanfree-20261221/n21-f32-vmul/work`;命令行原样记在 `status.json` 的 `argv`,无 `--update*`。)

- rc=0,`passed=true, partial=false, whole_kernel_verified=true`,耗时 662 s,子进程最大 RSS 约 1.9 GiB;从空目录 `gate1/run` 运行,只此一次完整门禁(无重试)。
- 运行目录:`work/gate1/run`;日志:`work/logs/gate1.log`、`gate1/run/*.log`。
- 义务数与原包相同:NEON 60,RVV 36×3,spec 21×3,共 231(NEON、spec 的 VC 名称已与原包逐一核对相同,RVV 个数相同;只是证明内容变了)。每个单元 `VC_Correct` 闭合,每条义务 `Print Assumptions` 只含白名单公理(标准经典公理与 QCP 的 `sizeof_*` 抽象),无 `addr_of_arrow_field_inv`、无 `Admitted`(check.py 同时对源文件 grep)。
- 新增门禁 `no_value_condition_in_require`:`spec.c` 和生成的 neon/rvv128/256/512/spec128/256/512 七个 kernel.c 的所有 Require 子句里,不得出现 `nan|finite|nonneg|mul_ok|C-017|isnan`;并检查 `Model.v` 里 `mul_len` 的定义不含 nan/finite。
- B1:`scan_goal.py`(包内 `tools/scan_goal.py`,门禁里对每个单元运行)全部 `0 VCs with duplicate-address LHS`(neon 71 VC、rvv 45 VC、spec 35 VC,每个 VLEN 各一份),见 `gate1/run/*-b1.log`。
- 原版逐位不等价在门禁里重放:`difftest/status.json` 的 `originals_bit_equivalent=false`,QEMU 11.1.3、三种 VLEN 各 97,152 lane,RVV 每组 31,849 个逐位差异,`non_nan_output_differences=0`;最小见证 `A[0]=0x7fc01234, B[0]=0x3f800000`:NEON 输出 0x7fc01234,RVV 输出 0x7fc00000。原版与规则工具生成版逐位一致(NEON、RVV 三个 VLEN)。
- intrinsic 差分:门禁里重新运行并重生成 Coq 数据文件,19 个模型文件通过,2 个翻位负对照被拒绝(`intrinsic-difftest/status.json`,216 s)。

## 环境
见 `ENV-NOTES.md`(已先于证明交付)。与原包不同的几处:QEMU 7.2 取自 `shared/qemu-7.2`(见上方更正);XNNPACK 867d5a34 头文件子集置于包内 `deps/xnnpack-867d5a34`;`env-exec.sh`、`coq-flags.json`、python3/gcc/timeout/prlimit 哈希更新;4 个 `.lia.cache` 条目从 ledger 去掉。`symexec`、`StrategyCheck`、`coqc`、zig、QEMU 11.1.3 的哈希与原 ledger 完全一致。

## spec.c 前后对照

前(原包):
```
/*@ With (X Y : list fp32) (vf : Z -> Z)
 Require batch > 0 && batch % 4 == 0 && ... && vsl_ok(E1_RVV_MAXVL, vf) && mul_ok(batch / 4, X, Y) && <布局>
 Ensure __return == 1 && outputs_related(batch@pre / 4, mul_values(batch@pre / 4, X, Y), mul_values(batch@pre / 4, X, Y)) &&
   <布局,两个输出都是 mul_values(...)> */
```
其中 `mul_ok n X Y` = 长度 n+3 ∧ 对 j<n:`X[j]`、`Y[j]`、`X[j]*Y[j]` 都不是 NaN(C-017b)。注意旧后置条件把两个输出都写成同一个列表 `mul_values`,这只在无 NaN 时对 NEON 成立。

后(现包):
```
/*@ With (X Y : list fp32) (vf : Z -> Z)
 Require batch > 0 && batch % 4 == 0 && input_a != 0 && input_b != 0 && out_neon != 0 && out_rvv != 0 &&
   vsl_ok(E1_RVV_MAXVL, vf) && mul_len(batch / 4, X, Y) &&
   FloatArray::full(input_a, batch/4+3, X) * FloatArray::full(input_b, batch/4+3, Y) *
   FloatArray::undef_full(out_neon, batch/4) * FloatArray::undef_full(out_rvv, batch/4)
 Ensure exists (L : list fp32) (R : list fp32), __return == 1 && outputs_related(batch@pre / 4, L, R) &&
   FloatArray::full(input_a@pre, ..., X) * FloatArray::full(input_b@pre, ..., Y) *
   FloatArray::full(out_neon@pre, batch@pre / 4, L) * FloatArray::full(out_rvv@pre, batch@pre / 4, R) */
```
`mul_len n X Y := Zlength X = n+3 ∧ Zlength Y = n+3`(只留长度)。L、R 就是两个输出缓冲区的真实内容。`outputs_related`、`observed`(数值相等或同为 NaN)、`compare_outputs`(真实调用并证明返回 1)均未改。`spec.c` 注释里去掉了 C-017b。`ledger.json` 的 `conditions` 改为 `["C-018"]`,check.py 结论文字和 README 同步更新。

## 证明结构(新增/修改)

- RVV 一侧:后置条件是精确列表 `mul_values`,只是把 `mul_ok` 换成 `mul_len`,证明几乎不变(仅 `test_rvv_entail_wit_2` 的 destruct 模式)。
- NEON 一侧:合同 `Ensure exists O, mul_related(batch@pre/4, X, Y, O) && ... full(output@pre, batch@pre/4, O)`,循环不变式 `Inv exists (k:Z)(O:list fp32), ... mul_related(k,X,Y,O) && full(output@pre,k,O)`。`mul_related n X Y O` = `Zlength O = n ∧ ∀j<n, nan_eqv (bits32 O[j]) (rv_fmul (bits32 X[j]) (bits32 Y[j]))`。
- 引理:
  - `Model.v`:删除 `mul_ok`;新增 `mul_len`、`mul_related`、`mul_related_zero`、`mul_related_self`。
  - `Numeric.v`(新文件,取自样板 c22 `Numeric.v` 原样复制):`bsn_mul_comm`、`fp32_mul_comm`、`neon_mul_qcp` 等。
  - `Arithmetic.v`(重写):`nl_mul_range`、`nl_rv_mul`、`nl_rv_mul_swap`(NEON 标量乘与 `rv_fmul` 在 `nan_eqv` 下相等,两种操作数顺序)、`neon_mul_lane`(单 lane,不带任何 NaN 条件,取代旧的 `mul_lane_bridge/swap` 与带 `mul_ok` 的 `neon_mul_lane`)。
  - `Blocks.v`:删除 `neon_store_slice`/`store_*_slice`(旧版);新增 `neon_slice`、`slice_length`、`append_neon`(一个 NEON 块的前 n 个 lane 延长已相关前缀)、`store4/3/2/1_slice`、`merge_output`;保留 `rvv_mul_block`、`join_mul_block`。
  - `Observation.v`:新增 `nan_eqv_observed`(位级 `nan_eqv` ⇒ 原 `observed`)和 `related_outputs`(`mul_related ⇒ outputs_related O (mul_values ...)`)。原有定义与引理不变。
  - `Witness.v`:非空性见证改为含 NaN:batch=8,`X=[0x7fc01234, +Inf, 0,0,0]`,`Y=[1.0,0,0,0,0]`;证明 `X[0]` 是 NaN、`+Inf*0` 这一 lane 的乘积是由非 NaN 输入生成的 NaN、`mul_len`、`vsl_ok`、`mul_related` 和 `outputs_related`。
- 手写证明改动:`test_neon_entail_wit_1/2`、`test_neon_return_wit_1/2/3/5`、`test_rvv_entail_wit_2`、`equivalent_partial_solve_wit_3(_pure)`、`equivalent_return_wit_1`;其余手写证明文件未动。
- 注解生成器:`gen_neon.py`(合同、Inv、Extern)、`gen_rvv.py`、`gen_spec.py` 按上面改;C 源码 token 等价检查(`tokens(s)==tokens(original)`)仍在,源码与规则工具均未改。
- `check.py` 的计数不变(60/36/21,原因:VC 个数没变);改动:模型层加入 `Numeric`、numerical-assumptions 审计加入新引理、新门禁 `no_value_condition_in_require`、结论文字、环境重新钉住(见 ENV-NOTES)。

## Print Assumptions
全部审计块(7 个 prove 单元共 231 条 VC 的 `proof_of_*`、25 条策略引理、数值/见证常量 `neon_mul_qcp, neon_mul_lane, append_neon, rvv_mul_block, related_outputs, spec_witness, original_nan_lane_difference`)只出现白名单公理:`sig_not_dec`、`sig_forall_dec`、`functional_extensionality_dep`、`classic`、`propositional_extensionality`、QCP 的 `sizeof_union/struct/enum/alias_type`;没有 `addr_of_arrow_field_inv`、`Admitted`。

## 失败与重试
- `frontends-only` 第一次(`dev/fe1`)因 XNNPACK 头文件缺失失败,见 ENV-NOTES(环境问题,不是证明问题)。
- 证明开发中没有出现连续失败 6 次的位置;`return_wit_1/2/3` 的新证明首次编译即通过,`equivalent_partial_solve_wit_3` 第一版因 `destruct PreH2` 吃掉了 `mul_related` 需要改成 `pose proof`。
- 完整门禁共跑 2 次:gate1 因缺 7.2 配置作废,gate2 为最终结果,均首次通过。

## 备注
- 本包的 `deps/xnnpack-867d5a34`(1.7 MB,来自 `/scratch/meridian/88/tools/xnnpack` 的 git 对象,`git archive 867d5a34`)已写进 ledger;其余 worker 用同一份。
