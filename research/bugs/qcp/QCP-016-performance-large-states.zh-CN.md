# QCP-016（合并条目）：状态较大时的性能问题：`sep_apply` 的预合一、`vc_auto` 的逐对合一、基于 `infer()` 的策略配对、符号执行与 coqc 的内存

> 下文路径以 `W=build/e2e3-workers-20261106` 为前缀。都是性能问题，不影响可靠性。各项的数字来自 worker 在共享机器上的实测（负载均值几百），波动很大。

- **版本：** QCP 2.1.4 及其自带的 Coq 证明库（`sep_apply`、`entailer!`）。
- **类别：** 性能。

## 1. `sep_apply` 的 `unify_prewithgoal` 预处理，在大目标上一步就超过 1 小时（W13）

- **现象：** QCP 的 `sep_apply` 先对“引理的每个原子 × 目标的每个原子”做 `unify`。目标约有 100 个单元时，一个 31 原子的输出侧引理单步就要超过 1 小时。如果引理已经完全实例化，这一步是白做的。
- **最小对照：** `$W/w13-e3-vtanh/work/dev/coq/Unit/mt_e22.v`。逐步计时：lift 0.9 s、assoc 9 s、rewrite 0.7 s，`unify_prewithgoal` 单步超过 4 min。
- **绕法：** `$W/w13-e3-vtanh/work/proof/coq/Unit/vtanh_head.v` 中的 `fsep_apply`，逐字拷贝 QCP 的 `sep_apply`，只去掉 `unify_prewithgoal`。`mk_k_entail_wit_2` 从超过 3600 s（没跑完）降到 2243 s。
- **出处：** W13 REPORT 第 43 行、第 91 行第 2 条。

## 2. `vc_auto`（`entailer!`）对 16 宽循环体 VC 要 6600–7200+ s（W13）

- **现象：** `partial_solve_wit_143/144/147` 中，单元值是上百个节点的表达式树（整条有理 tanh），`entailer!` 逐对 unify。结果是两个分别用了 6609 s、6659 s，第三个超过 7140 s 被杀，超出单文件 7200 s 的限额。
- **绕法：** `$W/w13-e3-vtanh/work/proof/coq/AvxShim/AvxAuto.v` 中的 `vc_abs`/`vc_auto_x`：先用 `set … in *` 把每个单元的值抽出来，再 `clearbody` 成不透明变量（两侧用同一个变量）；失败时退回原来的 `vc_auto`。这是对目标做泛化，通过检查的证明仍然是原 VC 的证明。上面三个 VC 降到 851/873/851 s，其他慢引理快 2–5 倍。
- **出处：** W13 REPORT 第 45 行。
- **相关：** W06 观察到 Qed 比战术慢几个数量级，原因是内核检查不遵守局部的 `with_strategy`，用全局 `Strategy opaque` 解决（W06 REPORT 第 32、52 行）。这是 Coq 内核的行为，不是 QCP 的。

## 3. 基于 `infer()` 的成对匹配策略在原子多时爆炸（W06）

- **现象：** 形如 `left: full(?p,..) at 0; right: undef_full(?q,..) at 1; check: infer(q == p)` 的 core 策略，对每一对候选原子都调用一次证明器。状态里约有 100 个原子时，每条语句的耗时随原子数急剧增长。
- **数字：** hz3 233 s 对 26 s；整核 128 循环从估计的约 10 h 降到约 12 min。**这些数字来自监督者 memory 记录 `vekto-qcp-strategy-perf.md`**。W06 的 `scratch/hz3/prog.log`、`prog2.log` 存在（约 7–9 MB），但本次整理没有从中核对出这些计时，W06 REPORT 里也没有找到对应的文字（证据未找到）。W26 REPORT 第 115 行引用了同一条记录。
- **绕法：** 用同一个元变量写两次（`full(?p,?n,?l)` / `undef_full(?p,?n)`），不写 `check`，做纯语法匹配。只在廉价的模式匹配之后，才用 `infer` 做检查。
- **定性：** 主要是策略写法的问题。QCP 对 `infer` 的调用代价是否合理，没有评估。

## 4. 整核符号执行的时间与内存

- **按值结构体向量 + `where` 的形式超线性变慢：** W06 的 AVX2 整核 QCP 跑了 3.5 小时、57 GB，日志停在函数入口后再无进展，被监督者终止（`$W/w06-e2-x8lut/work/SUPERVISOR-NOTICE-qcp-hang.md`）。W07 有一次同样长时间卡住（1h40）。规则工具 v1.10 的 X-C 出参形式就是为此引入的（`tools/rvv_ptr_lower/README.zh-CN.md` v1.10 一节）。
- **整核 QCP 用时：** W13 NEON 整核 13500/7399/10439 s，prlimit 96 GiB（W13 REPORT 第 65 行）。W25 NEON 整核 `u3` 用了 13775 s（`$W/w25-e3-qs8vadd/work/scratch/q/u3/rc.txt`）。

## 5. coqc 的内存

- **实测峰值：** 单个 coqc 到过 78 GB、47 GB（W10，`$W/w10-e2-f32vsigmoid/work/SUPERVISOR-NOTICE-mem.md`）；同一个 `AvxBlocks.v` 的两个 coqc 分别到过 132 GB 和 86 GB（W25，`$W/w25-e3-qs8vadd/work/SUPERVISOR-NOTICE-mem.md`）。整核 x86 的 goal 可达 70–85 MB（`$W/PROOF-GUIDE.zh-CN.md` 第 164 行）。
- **“每个 coqc 8–20 GiB”的说法：** 本次整理没有找到这个区间的直接统计（证据未找到）。上面的峰值远高于这个区间；COMMON-RULES 的规定是单个 coqc 不超过 32 GiB、超出就拆文件。
- **绕法：** 按 VC 分片，每个文件放更少的 VC（W06 的 32 个分片、W13 `--chunk 1`、W10 的分块）。每个 coqc 都要加 `timeout` 和 `prlimit --as`。

## 发现者

W13（vtanh）、W06（x8-lut）、W07、W10、W25；监督者通知和 memory 记录。出处见各项。

## 状态

都是证明层或工具层的绕法，QCP 本身没有改动。**未向 QCP 作者报告。**
