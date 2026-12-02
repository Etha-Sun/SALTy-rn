# c04：f32-conv-hwc2chw 第一阶段计划

日期：2026-11-11。状态：**第一阶段完成；缺统一库接口，停止等待监督者。没有整核证明，也没有本轮 C/QEMU 反例复现。**

## 1. 范围和可行性判断

已完整读取 `../BRIEF.md`、`../../E1-COMMON.zh-CN.md`，并按项目交接阅读 Introduction V2、实验设计、执行政策、E1 配对说明。已核对复用图的本核条目、旧包 README/spec/修复说明及主要模型、统一库裁定和设计、W22 `pkg-v3/proof/check.py` 的验收结构。

分支为 `vekto`，仓库已有大量其他任务的修改。本轮只在本 work 下写文档及审计数据，不提交 git、不读取工作树 `kernels/target/*.c`、不修改源码或共享依赖。

目标仍为原始 A 与最终 Bopt，在 RVV VLEN128/256/512 下比较全部合法输入。当前不能进入正式 QCP 证明：统一库缺 A 的 6 个接口、Bopt 的全部 18 个实际调用接口，另缺部分 RVV 类型和复制接口。详见 [REQUEST-INTRINSIC.md](REQUEST-INTRINSIC.md)。没有为绕开缺口而自写合同、替换 intrinsic 或沿用旧合同。

**建议监督者先补库，再批准一个短的原版反例复现阶段。** 源码顺序分析表明有限数也可能不等价；即使解决 NaN，也不能直接进入原版等价性闭合。工具 v1.15 的帮助入口可运行，但本轮未执行 lowering/QCP；前端可行性仍未确认，不能沿用旧版工具成功记录作本轮结论。

## 2. 源码身份与差异

| 对象 | 来源 | 本地文件 SHA256 |
| --- | --- | --- |
| A | `keaganchern/SALTy-rn@be16280c7`，由任务预抽取 | `87a57d56fc8836dd5394e59ab113fd6bd7d328023fc68e214ae0b42168eaea58` |
| Bopt | `keaganchern/optimized-rvv-kernels@80feb4564`，由任务预抽取 | `002c8cca60bac18e1cd31405bf10325e182b714a97be007a5d1a61045196d782` |
| harness | 任务预抽取原 harness | `6c53f7bf04d6b3fbdda7599926410f395c5003527dcb2f1229f40e323dcb43a0` |

身份来源是任务交付，未重新联网拉取上游。A 的哈希也与旧包保存的原始 A 记录一致。完整依赖哈希和按正确改写名称匹配的接口清单见 [assessment/phase1-audit.json](assessment/phase1-audit.json)；本次检查的 7 个统一库合同/模型文件均与库内 `SHA256SUMS` 一致。

两侧共同采用 3×3、stride2、3 输入通道、每块 4 输出通道，权重块为 112 个 float：bias 为 `w[lane]`，tap 为 `w[4+(dx*9+ci*3+ky)*4+lane]`。输出为 CHW，步长以字节计。末行和尾通道会让写指针别名，必须保留 row1 后 row0、每行 channel0..3 的真实写序，不能假定 padding 权重重复。

| 项目 | A 原始 NEON | Bopt 最终 RVV | 证明影响 |
| --- | --- | --- | --- |
| 向量方向 | 4 个输出通道，宽度每轮 2 点 | m1 向量沿输出宽度，8 个累加器 | 旧逐字段向量 VC 不能直接复用 |
| FMA 顺序 | 每个累加器 `dx → ci → ky` | 每个累加器 `ky → dx → ci` | 舍入顺序改变，不能重结合 |
| 左边界 | 初始前列为 +0，仍执行 FMA | 无掩码 segment load 后 merge 为 +0 | 数值填零类似，实际读地址不同 |
| 右边界 | 尾部对缺失右 tap 跳过 FMA | mask2 把输入选成 0，仍执行 FMA | `0×Inf` 可产生额外 NaN |
| 加载 | 连续 NEON load，尾部另有 lane load | `vlseg6`、tuple 提取、slide 和额外标量读 | Bopt 在屏蔽前已读内存 |
| clamp | 传播 NaN 的 `vmaxq/vminq` | number 语义的 `vfmax/vfmin` | NaN/有限输出可能不同 |
| 宽度索引 | size_t 游标 | int32 lane 和 `(int32_t)input_width` | 大宽度截断必须调查调用域 |

本核没有发现应将 m1 固定为 4 lanes 的依据。实际 `VLMAX=VLEN/32`，三档为 4/8/16；`max_vl` 只初始化索引，每轮由 `vsetvl(ow)` 选长。tuple 是 6 组 m1，而不是单个 6-lane 向量。后续须覆盖所有符合库 `vsl_ok` 的确定性函数 `vf`，不能固定成 `min(AVL,VLMAX)`。复用图的 `1/16` 是旧 RVV 对 Bopt 的向量操作重合数；本轮按 C 名字计得 16 个向量接口加 2 个选长接口，共 18 个，不能把该比例当统一库覆盖率。

## 3. 反例候选和分诊顺序

以下都是**源码推导候选，未在本轮运行或形式化验证**。旧包的反例绑定旧 RVV，不能直接移记成 Bopt 结果。

1. **有限数舍入顺序，优先级最高。** 取 H=W=5、Top=1、Start=1、End=2、C=4，图像全 1、zero 行全 0，所有通道 bias 为 `2^24`。每个 lane 仅保留 `w[8+lane]=1`（dx0/ci0/ky1）和 `w[16+lane]=-2^24`（dx0/ci1/ky0），其余权重 0，clamp 为 [-2^25,2^25]。观察 y=1、x=1：A 先计算 `round(2^24+1)=2^24` 再减 `2^24`，预测为 0；Bopt 先减 `2^24` 再加 1，预测为 1。两次乘法均精确，FMA 也不能消除该顺序差异。复现时为 input/zero 提供真实可读前后余量以隔离加载问题，保存完整分配及指针偏移，不把这些诊断余量写成通用 spec 条件。
2. **先读后屏蔽。** Bopt 第58–62行将五行基址回退 3 float；第147–154行的 `vlseg6` 无 mask，因此左端可读到 input/zero 之前。第166–169行还无条件读取 `i_ptr[6*vl+0..2]`，即使 mask2 为假。A 的旧 footprint 只有后置额外 3 float，不涵盖 Bopt 的前置读。先做精确 footprint 对照，再用 guard-page/QEMU 或合适检测器复现，不能把 merge 当 masked load。
3. **NaN clamp。** qNaN bias、有限零权重、有限输入、lo=-2/hi=2：A 预测保留 NaN，Bopt 预测得到 -2。这是 NaN 对有限值差异，旧观察关系也能区分，属于 P-NaN 同类；不是重启已暂停的 payload 全量审计。
4. **右 tap 缺失。** 奇数 W 的最后输出，右 tap 的权重取 Inf，验证 A 跳过与 Bopt 执行 `0×Inf` 的差异；clamp 可使其表现为有限值差异，须记录完整累加轨迹。
5. **int32 宽度。** W≥2^31 时有比较截断风险，暂不分配巨大图像。先查固定 XNNPACK 调用/reshape/init 及内存约束，再决定是可达错误还是有来源的条件。

原 harness 使用小整数，明确避开 NaN，且对照是 scalar 与 RVV，没有运行 A；其范围小于本核契约，不能作为原版等价依据，也会掩盖舍入顺序差异。以后新增 harness 必须直接调用两份原始函数体；它是测试设施，不允许改写 kernel C。

发现实际反例后，按 L1–L3 先查固定 XNNPACK 调用和 init。只有证明实际合法调用蕴含新条件，才能提出 `[VEKTO-C-候选]`；有限数顺序差异不能仅以“harness 都是小整数”排除。可达错误保留 A≉Bopt 为主结果，另提出 `[VEKTO-V-候选]`。任何运行源码修复须由批准的规则工具支持；规则外修复先提交补丁和等价/行为说明，走监督者预审及用户签字，不在当前包中实现。

## 4. 复用范围

旧包根：`build/qcp-kernel-framework/verification/qcp/verified/f32-conv-hwc2chw/`。其 `proof/status.json` 历史记录声称修复/兼容变体的 13 个 C 单元、19 个函数体、1748 条义务闭合；这是历史记录，本轮没有重放，且旧 A/B 实现都不是当前配对。

| 资产 | 复用方式与限制 |
| --- | --- |
| `proof/REPAIR.zh-CN.md`、`repair-*.patch`、`original-native-counterexample-status.json` | 复用左/右/纵向 padding、NaN、位宽和写序诊断；不应用旧补丁。历史反例是 C 指令仿真记录，不是本轮物理 ISA/QEMU 信用 |
| `proof/coq/HwcProgramModel.v` | 复用权重打包、坐标、有效尾通道、footprint 的数学结构；旧 `hc_rvv_pixel` 明确调用修复语义，不能代表 Bopt |
| `proof/coq/MemoryModel.v`、`OutputMemory.v` | 复用 readonly map、输出初态及未写帧的思路；显式核对与统一数组谓词的桥接 |
| `proof/coq/HwcProgressModel.v`、`HwcArithmeticFacts.v`、`KernelPointers.v` | 复用输出写序、进度和地址算术引理；新增 4/8/16 lanes 的分块对应，不继承旧 VLEN128 限定 |
| `proof/coq/FmaModel.v`、`Model.v` | 仅选择 FMA 数学事实、观察关系和反例分析；旧 intrinsic 语义不能替代统一库，需从库导出对应桥接 |
| `NeonKernelModel.v`、`RvvKernelModel.v` 及旧 VC 分解 | 参考不变量结构；它们依赖旧记录类型和 helper，不能照搬为当前原函数体已证 |
| W22 `pkg-v3/proof/check.py`、ledger、witness、bridge/spec 结构 | 复用门禁架构和 CLI/partial 约定；合同来源改为统一库，不能复制其已被替代的 intrinsic 合同。W22 中禁所有 `exists` 的旧检查也须服从现统一库的紧关系和 tail 裁定 |

新工作主要是统一库接口接通、原版反例及可达性证据、原 A 和 Bopt 的独立真实函数体链、两种累加调度对应，以及经批准修复后的完整门禁。旧包的普通 helper 抽取不能直接使用：当前只允许规则工具改写，不允许因证明方便手工抽取算法 helper。

复用评级维持 low。估计可省去 1–2 人日的布局/边界重新分析和门禁设计，但不是实测节省；预计原版 VC 大部分需重建，不能承诺大比例代码复用。

## 5. 第二阶段建议（均未执行）

1. 监督者补齐请求中的统一库接口/类型及其验证，更新 SHA256SUMS；审查本 PLAN。随后重新冻结库和工具实际 SHA，不改共享库。
2. 用规则工具 v1.15 对两份原版做小型转换检查。NEON 按 `--isa neon --preprocessed --config config-neon-xc.json` 路径，RVV 用普通 lowering；保存完整命令、退出码、确定性/幂等结果。QCP-B1、006/007、tuple 支持作为前端风险单列。遇到缺规则即报告，不手改 C 绕过。
3. 对上列候选先做原始函数体的 C/QEMU 复现（RVV 三档 VLEN），核对调用域，最小化证据；通过原版反例门禁后再决定条件版/修复版。
4. 准备 `pkg/{impl,spec,proof}`、spec.c、ledger.json。保持原版和候选身份分离，忠实覆盖尾行/尾通道、只读别名、输出初态、未写帧和全部 binary32；对 `vf` 全称量化，不增加项目公理，不使用 `addr_of_arrow_field_inv`。
5. 门禁至少包括：统一合同逐字比较及变异负控、原版 difftest 重跑、C/QEMU 反例重跑、非空 witness、普通函数体 call closure、B1 扫描、从空目录重新生成/编译所有主函数和 helper VC、逐依赖 Print Assumptions 对 STANDARD 白名单。ledger 钉工具/库/源码哈希、编译命令和浮点环境，检查 `-ffp-contract=off` 等前提。融合 intrinsic 仍按单次舍入处理。
6. 所有正式批量验证配置 `--jobs 32`，按共享池可用预算协调；每个 coqc 有有限 timeout，内存上限不超过32GiB，建议先16GiB/进程。32×16GiB 的聚合预算由监督者协调，不静默降 jobs。部分执行写 `partial=true` 且不得 rc=0。

最终命令（**仅供包完成后运行，当前没有 pkg/check.py**）：

```sh
python3 pkg/proof/check.py --jobs 32 --run-dir <全新空目录>
```

预计补库后的 lowering/前端检查约0.5–2小时；反例及调用域分诊约0.5–1日；若需完整原函数体/修复变体证明，约3–10人日且不保证闭合，库建设和审批等待另计。完整重放很可能超过2小时，届时由监督者执行上述命令；worker 不擅自启动长跑。

## 6. 停止点和需要监督者

- 补库请求：[REQUEST-INTRINSIC.md](REQUEST-INTRINSIC.md)，18个 RVV + 6个 NEON 接口，以及相关类型/复制支持。
- 批准下一阶段首先复现有限数重排、访存和 NaN 候选，而非预设原版可证等价。
- 若前端需要算法 helper 抽取、tuple 新规则或运行源码修复，安排规则工具支持或明确人工审核流程；本轮没有实施。
- 最终观察关系、真实调用域和任何条件/变体均待证据与审查，不预先缩域。

本阶段只有只读检查与文档产物；没有启动 coqc、QCP、QEMU 或性能测试，没有失败 VC 或证明重试。一次接口盘点先后校正为库实际 `qcpo_`/`qcp_p_` 命名，交付 JSON 已按正确声明名重新核对。Token/API用量没有可用原始usage，记未知；终端操作墙钟不等于整轮成本。
