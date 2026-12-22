完成:c28 f32-vcmul 已去掉 C-017b(无 NaN)条件,对任意输入(含 NaN、Inf、0*Inf、Inf-Inf 等)证明 A(NEON)==Bopt(RVV),VLEN 128/256/512,未发现"一边 NaN、一边数值"或非 NaN 数值不同的输入。最终门禁 rc=0(runs/gate2,见文末收据)。

# n28 c28 f32-vcmul:去掉"无 NaN"条件

## 最终门禁

- 门禁 1(开发期整包验证):`flock .../shared/gate.lock python3 pkg/proof/check.py --jobs 32 --run-dir runs/gate1 --repo /scratch/meridian/88/tools/lean` → **rc=0**,1026 s,passed=true、partial=false、whole_kernel_verified=true。目录 `runs/gate1`,日志 `logs/gate1.log`。之后只改了 `pkg/spec/NaN-DIFFERENCE.json` 的一个元数据字符串("condition" 字段不再写"outside C-017b"),重新封印。
- 门禁 2(最终包):命令同上,`--run-dir runs/gate2`,结果见本文末尾"门禁 2 收据"。
- 义务数(与原包相同,449 项):neon128 98;rvv128/256/512 各 87;spec(caller+比较器+公共单元)128/256/512 各 30。Assumptions 区块 119 + 98×3 + 45×3 = 548。义务数没有变化,所以 `check.py` 里没有计数需要改。
- 门禁里的其余项均通过:调用闭包与合同逐字比较及 Require/Ensure 变异拒绝(neon、rvv 三配置、caller 的 test_neon/test_rvv 与证明函数体时的合同字节相等,变异各 2 项被拒)、B1 扫描(7 个 goal 文件均为 "0 VCs with duplicate-address LHS",命令 `tools/scan_goal.py`,即包内的 B1 扫描器,由 check.py 对每个 `flat_goal.v` 调用并断言)、注释前后 C token 比较、22 个 QEMU 场景(7.2 与 11.1.3 两套都在)、原版反例在 C/QEMU 级重放(每种 VLEN 2079 处位差异,全部双方 NaN,非 NaN 差异 0)。

## 规格:spec.c 前后对照

删去:`cm_ok(batch/4,X,Y)`(含 NaN 的部分)、`[VEKTO-C-017b]`;留下:`batch>0`、`batch%4==0`、指针非空、`vsl_ok`、C-018(缓冲区互不重叠:两输入加两个输出各用独立 `FloatArray` 资源)、尾部可读格子(输入各 2n+3 个已定义 float,n=batch/4;该数组形状沿用原包,不放宽也不收紧)。新的 `cm_len(n,X,Y)` 只有 `Zlength X = 2n+3 /\ Zlength Y = 2n+3`。

```
- Require ... && cm_ok(batch / 4, X, Y) && ...
+ Require ... && cm_len(batch / 4, X, Y) && ...
- Ensure __return == 1 && full(out_neon, n, cm_piece 0 ..) * full(out_neon+n, n, cm_piece 1 ..) * full(out_rvv, ..cm_piece..) * ...
+ Ensure exists Lr Li Rr Ri, __return == 1 && outputs_related(n, Lr, Rr) && outputs_related(n, Li, Ri) &&
+   full(out_neon, n, Lr) * full(out_neon+n, n, Li) * full(out_rvv, n, Rr) * full(out_rvv+n, n, Ri) ...
```
Lr/Li/Rr/Ri 就是四块输出缓冲区的真实内容。`outputs_related` 保持原包定义(`observed` = `fp32_eq` 或双方 NaN),`compare_outputs`(spec/compare.c,一字未改)仍真实调用并证明返回 1(`comparison_result_related`,不是 `return 1`)。

NEON kernel 的合同(`gen_units.py` 生成,同时是 caller 用的合同,门禁逐字比较):后置 `exists Lr Li, fp_eqv(Lr, cm_piece 0 0 n n X Y) && fp_eqv(Li, cm_piece 1 ..) && full(output,n,Lr) * full(output+n,n,Li)`。RVV 的后置条件不变(精确列表 `cm_piece`,RVV 库的 `rv_fmul/rv_fsub/rv_fadd` 逐 lane,含 NaN 行为)。`fp_eqv A B` = 长度相等且逐 lane `nan_eqv`(比特相同,或同为 NaN)。

## 每一步运算与操作数顺序对应(用户要求先确认)

两侧同一数学计算:实部 `(ar*br) - (ai*bi)`,虚部 `(ar*bi) + (ai*br)`。
- NEON:`vaccr = vmulq(var,vbr); vacci = vmulq(var,vbi); vaccr = vmlsq(vaccr,vai,vbi); vacci = vmlaq(vacci,vai,vbr)`。`vmlsq(a,x,y)` 库合同 `relb_mls`:`a - x*y`(两次舍入,不融合;门禁强制 `-ffp-contract=off`),乘积操作数可交换;`vmlaq(a,x,y)`:`a + x*y`,乘积操作数、加法操作数都可交换。
- RVV:`vfmul(var,vbr); vfmul(var,vbi); vfmul(vai,vbi); vfsub(accr,temp_r); vfmul(vai,vbr); vfadd(vacci,temp_i)`。

逐步:`nl_fmul/nl_fadd/nl_fsub`(NEON 库的 FPProcessNaNs 语义:signaling 先、quiet 后,quiet 化;无 NaN 操作数而结果为 NaN 时是默认 NaN)与 `rv_fmul/rv_fadd/rv_fsub`(RVV 的 canonical NaN)在任意 32 位输入上 `nan_eqv`(`nl_mul_rv` 等);`rv_*` 对 `nan_eqv` 同余、乘与加可交换(同余/交换引理 `rv_mul_cong/rv_add_cong/rv_sub_cong/rv_mul_comm/rv_add_comm`,一个泛型引理 `rv_cong_gen/rv_comm_gen` 对三种运算各实例化一次)。每个 lane 沿"乘 → 减/加"传递:乘积一步 `nan_eqv`,下一步的第一个操作数是上一步结果(`nan_eqv` 而非相等),由同余引理接上,所以不会出现"一边 NaN 一边数值":NaN 结果当且仅当某操作数为 NaN 或无效运算(0*Inf、Inf-Inf),这一性质两侧相同。
这里没有加任何条件。没有出现"一边 NaN、一边数值"或非 NaN 数值不同的输入;QEMU 差分(7.2 与 11.1.3,三种 VLEN,128 组输入,16248 个输出 lane/配置)也只有双方都是 NaN 的位差异。

## 新增/修改的引理(全在 pkg/proof/coq,均进 Print Assumptions 门禁)

- `Model.v`:`cm_len`(代替 `cm_ok`)、`fp_eqv`、`fp_eqv_nil/refl/app`、`fp_eqv_cm_app`(前缀 + 新块 = 更长前缀)。
- `Numeric.v`(重写):`nl_fbin_nan_eqv`(把 c22 的 `neon_mul_qcp` 泛化到任意二元运算)、`nl_fbin_range`、`fp32_{mul,add,sub}_nan_{l,r}`、`nl_mul_rv/nl_add_rv/nl_sub_rv`、`rv_cong_gen/rv_comm_gen` 及六个实例、`mul_rel_lane/mls_rel_lane/mla_rel_lane` 与值域 `mls_rel_rng/mla_rel_rng`(NEON `*_rel` 关系两种操作数顺序都处理)、`cm_real_vals/cm_imag_vals`。
- `Neon.v`(重写):`real_lane/imag_lane`(`nan_eqv` 版本)、`neon_real_slice/neon_imag_slice`(结论 `fp_eqv`)。
- `Memory.v`:`merge_output`。`Observation.v`:`nan_eqv_observed`、`fp_eqv_outputs_related`、`cm_fp_eqv_related`。`SpecMemory.v`:`fp_eqv_zlength`、`cm_cmp_one`(`comparison_result`+`fp_eqv` ⇒ 返回值 1)。
- `Witness.v`:非空性见证含 NaN 输入(batch=4,ar=0x7fc00000,其余 +0):满足 `equivalent` 的前置条件(`cm_len`、`vsl_ok`),输入与输出均有 NaN(实部虚部均为 NaN),`outputs_related` 成立。
- 手写证明:`test_neon_entail_wit_{1,2}`、`test_neon_return_wit_{1,2,3,5}`、新增 `equivalent_return_wit_1`;`test_rvv_entail_wit_2`、`test_rvv_return_wit_2` 只把 `cm_ok` 解构改成 `cm_len`。`prove.py` 的通用战术里把 `comparison_result n X X r` 模式换成 `comparison_result n L (cm_piece ..) r` 加对应 `fp_eqv`,并加了 `Zlength L = n` 一条。
- 注解生成器:`gen_units.py`(NEON 合同/Inv:`exists k Lr Li`,`fp_eqv`)、`gen_spec.py`(`Extern` 列表)。

## Print Assumptions

数值/见证 33 项目标(`check.py` 的 `targets`)与 body/comparator/strategy 的 548 个区块全部通过标准白名单:只出现 Coq/Flocq 标准公理(`Classical_Prop.classic`、`functional_extensionality_dep`、`propositional_extensionality`、`ClassicalDedekindReals.*`)与 QCP 的 `CNotation.*`、`SeparationLogic.Snaive_C_Rules64.eval_addr`;没有 `addr_of_arrow_field_inv`、`Admitted`、`Axiom`、`Parameter`(`check.py` 对源码再 grep 一遍)。见 `runs/gate*/own/numeric-assumptions.log`、`runs/gate*/<tag>/proofs/final/Assumptions.log`。

## 环境重新钉住

见 `ENV-NOTES.md`:`symexec`、`StrategyCheck`、`coqc`、qcp、zig、QEMU 11.1.3、**QEMU 7.2 两个静态二进制(来自 `shared/qemu-7.2`)**哈希与原 ledger 完全相同(`seal.py` 硬断言);更新的只有 env-exec.sh、coq-flags.json、qcp-env(只含路径的包装脚本)、python3/gcc/timeout/prlimit。7.2 与 11.1.3 两套差分都在门禁里。统一库 SHA256SUMS 里 4 个 hvx 的 `.lia.cache`(运行缓存)在 a13 的库里不存在,门禁只容忍这 4 个路径缺失。

## 失败和重试

- 开发中:Numeric.v 两次编译失败(`bits32_of32` 在 NeonLib 与 RvvNan 里同名,`lia` 看不到 `M32`;改用本地 `bits32_of32_rng`)、`unfold lane at 1 3` 次序错误;Neon.v 的 `lia` 需要 `0<=n`(补了假设);`prove.py` 新战术里用带证据变量的 `eapply` 导致证明项不完整,改为显式参数 `cm_cmp_one m n X Y L r`。均未缩小条件。
- 同一处证明没有连续失败 6 次的情形。
- 整包门禁共跑 2 次(gate1 通过,gate2 为改元数据后的最终包);开发阶段 prepare 阶段跑 2 次(`dev/prep1`、`dev/prep2`,第二次因为我改了 Model.v 里的引理导致 QCP goal 需要重新对齐)。
- 没有 OOM。

## 修改清单(pkg 内)

- `impl/`:逐字节原版(身份由门禁与 `seal.py` 的 git blob、sha256 检查;与原包 diff 无差异)。
- 规则工具(tools-vendor):原包内 `rvv_ptr_lower` 1.23.10,一字节未动。
- `proof/check.py`、`proof/seal.py`:环境重新钉住、toolroot、新 targets、`.lia.cache` 容忍。其余文件如上。
- `spec/NaN-DIFFERENCE.json`:`condition` 字段改为准确描述。`README.zh-CN.md`、`spec/README.md`、`proof/REUSE.md`:去掉 C-017b 相关文字。`ledger.json`:`conditions` 只剩 `VEKTO-C-018`。

## 发现的问题 / 说明

- 差分观察到原版只有 NaN payload 位差异(NEON 保留输入 payload 并 quiet 化,RVV 给 canonical NaN 0x7fc00000);这和观察关系 R-000 一致,不是反例。
- 观察:本包的 NEON 合同把 `vmlsq/vmlaq` 当两次舍入;如果 gcc 用 `-ffp-contract=fast` 编译,会融合为 fmla/fmls,合同不覆盖。门禁检查实际编译命令行含 `-ffp-contract=off`。这是原包就有的边界,没有变。

## 门禁 2 收据(最终包)

- 命令:`flock /scratch/meridian/88/tools/lean/build/nanfree-20261221/shared/gate.lock python3 pkg/proof/check.py --jobs 32 --run-dir <work>/runs/gate2 --repo /scratch/meridian/88/tools/lean`(`status.json.argv` 记录完整命令行,没有 `--update*` 开关;`--repo-root` 在本包里叫 `--repo`)。
- 运行目录 `runs/gate2`(空目录起跑),日志 `logs/gate2.log`。**rc=0**,passed=true、partial=false、whole_kernel_verified=true,1025.2 s。
- 义务:neon128 98;rvv128/256/512 各 87;spec128/256/512 各 30,合计 449,全部 VC_Correct 通过。门禁结束后按 ledger 重核包内全部文件哈希无差异。
- 关于 QEMU 7.2:`shared/QEMU72-READY` 已在,7.2(`shared/qemu-7.2`)与 11.1.3 两个版本的场景都在最终门禁里。
