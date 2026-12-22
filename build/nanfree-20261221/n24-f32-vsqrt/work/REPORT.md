结论:完成(一处环境限制需监督者知悉,见"偏离")。c24 f32-vsqrt 去掉所有"无 NaN/有限/非负"条件后,对任意输入(NaN、±Inf、负数、-0、次正规数)证明 A(NEON)与 Bopt(RVV)的两个输出满足 R-000(数值相等或同为 NaN),VLEN 128/256/512 全部通过,完整门禁 rc=0。没有发现"一边 NaN 一边数值"或非 NaN 数值不同的输入,不触发公共说明第 6 条。

## 最终门禁

```
cd /scratch/meridian/88/tools/lean/build/nanfree-20261221/n24-f32-vsqrt/work/pkg
flock /scratch/meridian/88/tools/lean/build/nanfree-20261221/shared/gate.lock \
  python3 proof/check.py --jobs 32 --run-dir ../gate-run2 --repo-root /scratch/meridian/88/tools/lean
```
- rc=0,`passed=true, partial=false, whole_kernel_verified=true`,513.8 s,子进程最大 RSS 1.7 GiB。运行目录 `work/gate-run2/`(从空目录开始),日志 `work/logs/gate-run2.log`、`gate-run2/*.log`、`gate-run2/status.json`(`argv` 里是完整命令行,无 `--update*`)。
- 义务数 **198**(NEON 51、RVV 41×3、spec 8×3),与原包相同,所以 `check.py` 里的计数没改。全部通过 VC_Correct 与 Print Assumptions。
- gate-run1 是第一次完整门禁:198 条义务全部通过,但 `intrinsic-difftest` 因 `difftest/intrinsics.py` 仍按旧路径找 zig 而失败(rc=3),修后重跑。完整门禁共 2 次。

## spec.c 前后对照

前(原包):
```
/* C-017b/C-018; ... */
Require ... vsl_ok(E1_RVV_MAXVL, vf) && sqrt_ok(batch / 4, X) &&
  FloatArray::full(input, batch / 4 + 3, X) * undef_full(left, batch/4) * undef_full(right, batch/4)
Ensure __return == 1 && FloatArray::full(input@pre, ..., X) *
  FloatArray::full(left@pre, batch@pre/4, sqrt_values(batch@pre/4, X)) * FloatArray::full(right@pre, ..., sqrt_values(batch@pre/4, X))
```
其中 `sqrt_ok` = 长度 + 每个有效 lane 非 NaN + 非负非零排除 + sqrt 结果非 NaN。

后(本包 `pkg/spec.c`):
```
Require batch > 0 && batch % 4 == 0 && input != 0 && left != 0 && right != 0 &&
  vsl_ok(E1_RVV_MAXVL, vf) && Zlength(X) == batch / 4 + 3 &&
  FloatArray::full(input, batch/4 + 3, X) * undef_full(left, batch/4) * undef_full(right, batch/4)
Ensure exists (L : list fp32) (R : list fp32), __return == 1 && outputs_related(batch@pre/4, L, R) &&
  FloatArray::full(input@pre, batch@pre/4 + 3, X) * FloatArray::full(left@pre, batch@pre/4, L) * FloatArray::full(right@pre, batch@pre/4, R)
```
Require 里只剩长度、指针非空、缓冲区布局(含 n+3 个可读 padding 格子)、`vsl_ok`、C-018。`sqrt_ok` 谓词删除(长度部分改为 `Zlength(X) == batch/4 + 3` 内联)。L、R 就是两个输出缓冲区的内容。`outputs_related` 与 c22 样板相同:`Zlength L = Zlength R = n` 且逐 lane `nan_eqv`(比特相同或同为 NaN),即 R-000,没有放宽。

NEON 合同与循环不变式也改了:Ensure 为 `exists Y, sqrt_related(n, X, Y) && ... full(output@pre, n, Y)`;Inv 为 `exists k Y`,携带 `sqrt_related(k, X, Y)` 与 `full(output@pre, k, Y)`。RVV 合同只是把 `sqrt_ok` 换成 `Zlength(X) == batch/4 + 3`,后置条件仍是精确列表 `sqrt_values`。

注:`equivalent` 的 `return 1` 和原包、c22 样板一样是字面常量;本包没有 `compare_outputs` 函数,等价性在 Ensure 的 `outputs_related(L, R)` 中证明。

## 数学与引理(`pkg/proof/coq/`)

- `Numeric.v`(新):
  - `bsqrt_nan_eqv`:`Bsqrt` 的两个 NaN 选择函数(NEON 库的 `fp32_unary_nan` 与 RVV 的 `rv_nan1`)结果 `nan_eqv`(`BSN2B_nan_eqv`)。
  - `sqrt_nan_input`:NaN 输入的 `Bsqrt` 结果是 NaN。
  - `sqrt_neg_nonzero_nan`:负非零(含 -Inf)输入的 `Bsqrt` 结果是 NaN(通过 Flocq `split_bits` 取符号位,分 零/Inf/NaN/有限 四种构造讨论)。
  - `nl_fsqrt_range`:`nl_fsqrt` 结果在 [0, 2^32)。
  - **`nl_fsqrt_rv`**:对任意 32 位模式 x,`nan_eqv (nl_fsqrt x) (rv_fsqrt x)`。NEON 对 NaN 输入返回静默化的输入 NaN,对负非零返回默认 NaN 0x7fc00000;RVV 总返回规范 NaN 0x7fc00000;两者只在 NaN 的比特上不同。
- `Model.v`:删除 `sqrt_ok`、`sqrt_lane_bridge`;新增 `sqrt_related n X Y`(`Zlength Y = n` 且逐 lane `nan_eqv (bits32 Y[i]) (rv_fsqrt (bits32 X[i]))`)。`sqrt_values`(RVV 精确列表)保留。
- `NeonLane.v`(新):`active_lane`(一个 lane 的 NEON 结果与 RVV 值 `nan_eqv`)、`append_neon`(循环/尾部各块追加到 `sqrt_related`)、`neon_slice` 与 4/3/2/1 lane 的存储切片引理。原 `Blocks.v` 中依赖 `sqrt_ok` 的 `neon_sqrt_lane`、`neon_store_slice` 已删除。
- `Observation.v`(新):`outputs_related`(R-000),`related_outputs`:`sqrt_related n X Y -> outputs_related n Y (sqrt_values n X)`。
- `MemoryExtra.v`:新增 `merge_output`(`full p k Y ** full (p+k*4) n B |-- full p (k+n) (Y++B)`)。
- `Witness.v`:非空性见证改为 batch=20(n=5),输入含 NaN(0x7fd77afd)、-1.0、-0.0、+Inf、4.0,padding 为 -Inf 与 0;证明 `Zlength = n+3`、`vsl_ok`、首 lane 为 NaN、`sqrt_related 5 Winput Wneon`(Wneon 是 NEON 模型逐 lane 的输出)与 `outputs_related`。
- `Counterexample.v` 不变(NaN payload 原版不等价的模型层证明)。

手写 VC 证明(`proof/manual/*.v.inc`)改动:NEON 6 个(`entail_wit_1/2`、`return_wit_1/2/3/5`,因循环不变式多了 `Y` 与 `sqrt_related`)、RVV 2 个(`entail_wit_2`、`return_wit_2`,把 `sqrt_ok` 解构换成取 `Zlength X` 等式)、spec 1 个(`equivalent_return_wit_1`:`Exists Y (sqrt_values ..)` 后 `related_outputs`)。其余 90 个原样通过。生成器 `gen_neon.py`、`gen_rvv.py`、`gen_spec.py` 只改了合同/不变式注释,脚本里的 C token 相等断言仍在。

## Print Assumptions

`numerical-assumptions`(9 个常量:`sqrt_neg_nonzero_nan`、`nl_fsqrt_range`、`nl_fsqrt_rv`、`rvv_sqrt_block`、`active_lane`、`append_neon`、`related_outputs`、`spec_witness`、`original_nan_lane_difference`)以及每条义务的 `Print Assumptions`:只出现标准白名单里的四条经典公理(`ClassicalDedekindReals.sig_not_dec`、`sig_forall_dec`、`FunctionalExtensionality.functional_extensionality_dep`、`Classical_Prop.classic`)。没有 `Admitted`/`Axiom`/`Parameter`,没有 `addr_of_arrow_field_inv`(门禁对名字集合做白名单断言)。

## 反例重放(原版 kernel 上,门禁内)

原版 A 与 Bopt 仍逐位不等价:`difftest` 在 QEMU 7.2 与 11.1.3、VLEN 128/256/512 上,每组 97,152 个有效 lane,RVV 相对 NEON 有 **6,523 个比特差异,全部是双方 NaN**,`non_nan_differences = 0`(门禁断言)。NEON 自身 7.2 与 11.1.3 一致,工具生成版与原版逐位一致。原有的单元素反例(输入 0x7fd77afd → NEON 0x7fd77afd、RVV 0x7fc00000)仍在门禁内重放。

## 环境重新钉住

见 `ENV-NOTES.md`。symexec、coqc、zig、QEMU 11.1.3 与 7.2 的哈希与原 ledger 完全相同;env-exec.sh、coq-flags.json、gcc、python3、timeout、prlimit 的新旧值都记在表里。**保留了 QEMU 7.2**(`shared/qemu-7.2`,aarch64 `dce64b2d…`、riscv64 `3d25c6ec…`),门禁里 7.2 与 11.1.3 都执行。XNNPACK 867d5a34 头文件子集取自 n21 的同一份。4 个 `hvx/**/.lia.cache` 从 `build/e2e3-workers-20261106/intrinsics-v1.5/hvx/` 复制回来(哈希与库的 MANIFEST/SHA256SUMS 完全一致,所以保持库逐字节身份;n21 的做法是删条目)。

## 偏离与需要监督者知悉的事

1. **库自带的 255 条完整门禁(`deps/intrinsics-v1.7.4/check.py`)没有纳入本包最终门禁。** 原 c24 的 check.py 在最后调用它;在 a13 上它在第一步就因 `v174/tool-pins.json` 钉的是迁移前的 `env-exec.sh`、`coq-flags.json`(以及 gcc、python3)哈希而失败(`tool pin mismatch: coq-flags`,开发运行 `work/logs/dev-libgate1.log`)。库文件只读且被 manifest 钉住,不能改 pins。门禁里该项改为在 `status.json` 的 `gates.library_v174_full_gate` 中如实写"skipped on a13",并在 check.py 里写明原因。仍然保留:库全部文件按 ledger `package_sha256` 逐字节核对;本包用到的 19 个 intrinsic 模型检查与 2 个变异负控在 7.2 与 11.1.3 上重新执行并通过(`intrinsic-difftest`,门禁内真实重跑,不是比对旧输出)。c19/c21 等其他 n 包的 check.py 本来就不含这一项。请监督者裁定是否需要另行处理(例如更新库的 tool-pins)。
2. 开发阶段验证过:`--frontends-only`(QCP 前端、B1、合同逐字比较与变异、规则工具、原版/改写版差分)全绿;单独跑 `difftest/intrinsics.py`(dev/intr1)通过。
3. 本包没有 `compare_outputs`(与原包一致,见上)。

## B1 扫描

门禁内对全部 goal 文件执行 `tools/scan_goal.py`:neon 60 VCs、rvv×3 各 48 VCs、spec×3 各 9 VCs,**0 条同址重复左端 VC**(日志 `gate-run2/*-b1.log`)。

## 失败与重试

- 开发:`Numeric.v` 里 `cbn in Hsp`/`injection`(含 `Z.pos m - 2^23` 的有限数分支)会挂死,改用 `f_equal (fun t => fst (fst t))` 取符号位;`nia` 换成线性的 `Z.mod_divide`。
- repin 脚本第一版把 `qemu72_sha256` 覆盖成空表,已改为合并并加断言,手工恢复了两个哈希。
- 完整门禁 gate-run1:intrinsics.py 路径错误导致 rc=3(其余全部通过),已修;gate-run2 rc=0。

## 文件

`work/pkg/`(成品)、`work/ENV-NOTES.md`、`work/env-patches/`(repin 脚本、n21 的差异)、`work/gate-run2/`(最终运行)、`work/gate-run1/`(失败的第一次)、`work/devprove.py`/`devcoq.sh`/`devbuild.sh`(开发辅助,不属于门禁)。没有遗留后台进程。
