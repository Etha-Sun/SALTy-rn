# c33 qs8-f32-vcvt 执行计划（2026-11-29）

## 目标与执行约束

A 为冻结的 SALTy-rn@be16280c7 NEON，Bopt 为 optimized-rvv-kernels@80feb4564 RVV；只使用 impl/ 下抽取副本。目标是 VLEN128/256/512 的整核 C 层条件等价，保留原域差异。只写当前 work，不提交 git，不改原版，不继承 vegeta 的证明结论。

已完整读取 BRIEF、E1-COMMON 的所有追加条款及 E1-BATCH-NSV；本批覆盖旧规则：开发 jobs=8，最终 jobs=32，QCP 每进程≤64 GiB、coqc≤32 GiB、有限外层 timeout，无 Coq 战术 timeout。统一库固定 intrinsics-v1.7.3，工具须整体 vendor 到最终包；资源记录不能依赖 /usr/bin/time。计划写完直接进入第二阶段，但统一库缺项属于明确停止条件。

## A / Bopt 的差异与反例候选

- A 每轮 8 个 int8，先做 int16 加法，再扩展到 int32，转 binary32 并乘 scale；尾部按 4/2/1 写出，最后一次输入读取需要 8 字节可读范围。保守合同沿用 n+7 可读输入字节，不做访问范围实验。
- Bopt 将 int32 zero_point 转成 int8，使用 e8m2 → e16m4 → e32m8，每轮双缓冲、提前更新指针，再分别加载/转换/乘法/存储。三个 profile 的对应容量为 32/64/128 lane。必须允许第二块为零长度，不能删掉第二块。
- zero_point=128、x=0、scale=1、n=1 是静态推导的原域差异候选：A=-128，Bopt=128；尚未 QEMU 复现，不能登记为已验证反例。
- 条件 C-007（-128≤zero_point≤127）已在 CONDITIONS 中批准，继续时采用；C-018 输入/输出分离保持显式。此范围中 x-zp∈[-255,255]，两侧整数转换应精确一致。A 的 -zp 不会出现 INT32_MIN 问题。
- 需保留 scale 的特殊值与 NaN 观察关系审计；不能因困难擅自要求正 scale 或有限 scale。乘法 NaN 按统一库关系处理，整核观察关系需明确。
- 新发现：Bopt 的 vl2=vsetvl(batch-vl1) 在 batch≤VLMAX 时参数为 0，而库 vsetvl_e8m2 的 Require 是 0<avl。不能通过排除小 batch 消除此问题。

## 复用清单与边界

1. intrinsics-v1.7.3：NEON 的 14 个原生 intrinsic 均找到 qcpo_ 合同；RVV 6 个原生名字中 5 个找到对应合同，但转换缺失且 vsetvl 参数域不足。逐项核对证据见 evidence/intrinsic-audit.json。
2. 旧 verified/qs8-f32-vcvt：spec.c、proof/coq/Model.v、ProgramModel.v 的数学模型、尾部与列表引理可复用。旧 spec 允许全部 int32 zp，且旧 A 已修复，故不能直接采用其函数合同或整核结论，旧 intrinsic 合同一律不用。
3. W16 pkg-v3：proof/bridge/lanes 中 LaneBase、LaneLists、CvtEquiv、NeonLanes/NeonHeap 及 gen/manual_neon.py 的证明方法可复用。其 A 是 NEON u32、本题 A 为 u8；不能把其 VC 证明直接认作本题证明。AVX2 侧不用。估计可节省数学/NEON 桥接工作的一半左右，未实测。
4. c14-f32-vrndne/work/pkg：proof/check.py、contract_gate.py 的逐字合同与变异检查、三 VLEN 组织结构可复用；旧 runner 的固定并发、外部工具路径和资源限制不能直接照抄。W16 的门禁分层与非空 witness 同样可参考。

## 第二阶段顺序与预计工作量

1. 首先检查共享库覆盖情况。已确认缺项；按本批第 3.4 条写 REQUEST-INTRINSIC 并停止，等待指定共享库补齐。不在包里自行补合同。
2. 补库后先在原版上做 QEMU 差分：候选反例、C-007 边界、n=1..尾部及 VLMAX/2*VLMAX 边界；三 VLEN。用 Zig 交叉编译，结果及完整命令保存 status。原域反例的 L1 来源另核实，不能把静态推导当运行证据。
3. vendor 当前规则工具，确定性 lowering；构造双块 RVV 不变量；以统一库建立整数/浮点转换和输出观察桥接，再证明原版 A/Bopt 与 spec 的关联。
4. 组装可搬移 pkg，合同逐字/变异、B1、非空、call closure、工具哈希、intrinsic difftest 重跑、原版反例 QEMU、Print Assumptions 白名单均加入门禁。开发分阶段 jobs=8；最终空目录 jobs=32，搬移后完整重跑。
5. 报告条件、原域差异、部分正确性范围、成本及失败重试。无新增公理、无 kernel 修改。

补库后预计数小时开发，主要新工作是 RVV 双块不变量与转换桥接；尚未测量完整门禁时间，不能声称单次必定低于 2 小时。预计单次超过 2 小时则把完整命令交监督者运行。

## 2026-11-29 v1.7.4 恢复

MSG-LIB174 覆盖原固定库版本，改用 intrinsics-v1.7.4，并在 ledger 同时钉住 MANIFEST-v174.json 与 SHA256SUMS-v174。旧请求已解除；AVL=0 必须通过库的命名合同 where(avl0) 选择，不替换或修改旧合同。
原域 zp=128 的反例已在三个 VLEN 的原版 QEMU 中复现；C-007 下边界/特殊 scale 测试无观察差异。具体记录为 dev-originals-174/status.json。原版与 lowering 产物（包含工具 copy 宏体）同输入比较也通过，记录为 dev-lowered-diff-174/status.json。
C-007 的新核实来源为固定 XNNPACK@867d5a344 src/tensor.c 的 check_zero_point（64–70 行），xnn_validate_quantized_tensor 在 332 行调用该检查；microparams-init.c:1232 复制被检查的输入零点。该路径证据保存在 pkg/evidence/xnnpack-867d5a344；不据此宣称所有直接 ukernel 调用都会自动检查。

## 2026-11-29 / 30 最终门禁

开发阶段已完成整合，冻结包首次完整空目录门禁 `python3 pkg/proof/check.py --jobs 32 --run-dir final-174` 已通过：rc=0，passed=true、partial=false、whole_kernel_verified=true；506 个必需证明字段装配并通过假设白名单审计，全部九项门禁通过，墙钟 924.883 秒。结果不是 vegeta 历史证据。

包已复制到 `pkg-relocated-174-final/`，同一 ledger 与钉住源码身份一致；正在用 `python3 pkg-relocated-174-final/proof/check.py --jobs 32 --run-dir final-relocated-174` 从空目录完整复跑。首轮关键状态与审计已归档进 `pkg/evidence/final-174/`。交付前仍需确认搬移运行 rc=0 并更新 REPORT，不能把搬移运行的准备阶段当作复现成功。

## 2026-11-30 缓存身份修正与重新验收

前一对 `final-174` / `final-relocated-174` 的证明和九项门禁都通过，但最终归档复核发现 ledger 把 `.lia.cache` 当作源码钉住，而验证器的 cwd 是 pkg，运行会改变该缓存。此前结果保留，不能据此交付可再次复跑的包。

已修正：冻结脚本排除 `.cache`；移出包内求解器缓存；Runner 把所有验证器 cwd 设为各自 run 目录；完整门禁末尾新增 package_identity_after_replay，复核源码哈希未变。数学证明、kernel、规格及 intrinsic 合同未改。新 ledger 为 `4799e9dc3a1b297088d96311d0831fd33610e0ef816a1acc8c00d1e26da8b2b9`。

正在顺序运行 `final-174b` 和搬移 `final-relocated-174b`（均 jobs32，独立空目录）。外层 `dev-scripts/run-final-pair.py` 保存真实退出码到 `evidence/final-pair-174b.json`；整对有 7000 秒外层限制。只有新一对十项门禁完整通过且归档后，才将 REPORT 定稿为交付状态。

最终状态：搬移完整门禁也已通过（rc=0），两轮十项门禁全通过；REPORT.md 已定稿，状态与审计归档在 pkg/evidence。无待完成验证任务。
