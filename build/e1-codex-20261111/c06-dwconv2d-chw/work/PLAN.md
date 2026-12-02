# MSG-03c 当前执行说明

修复补丁已经授权并实现，不再等待签字或修复方式裁定。使用统一库 v1.6、批准工具 v1.19；保留原版不等价反例，证明 Bfix 对 A。当前全域像素模型、四个实际 helper、局部标量前缀、完整 lowered A 的 host 差分都已取得新证据；完整 C 循环及门禁仍未闭合。完整状态与重试记录以 REPORT.md 和 runs/*/status.json 为准。

下面保存第一阶段计划的历史，不再适用其中的缺库停止与旧工具版本判断。

---

# c06：f32-dwconv2d-chw 复用评估与执行计划

更新（MSG-03b-v16）：已完整重读消息及 E1-COMMON；改用 v1.6，三个缺项全部覆盖。
已继续完成两侧批准工具 lowering、原程序 QEMU 反例、L1/L2 分析和 Coq schedule 定理。
下文 v1.5 停止条件保留为第一阶段历史。当前状态及语义修复生成边界见 REPORT 和 REQUEST-REPAIR。

2026-11-11。已完整阅读 `../BRIEF.md` 与 `../../E1-COMMON.zh-CN.md`。
按 BRIEF 的较新指示，PLAN 写完继续第二阶段；遇到共同要求中的停止条件才暂停。
当前分支 `vekto`；仅写本工作目录，保留仓库其他未提交工作。

## 对象及差异

- A：`impl/f32-dwconv2d-chw.A-neon.c`，原始 NEON，sha256 `92203697f6f349fe1519cb50907639a2977d73caa56672f68bd2696e3d7d363d`。
- Bopt：`impl/f32-dwconv2d-chw.Bopt-rvv.c`，最终 RVV，sha256 `7e0969eada80d7c9f5c75d2a0b0e43cf927a9d779e34c3996af6b6b0717f21f4`。
- 目标配置：RVV VLEN 128/256/512，e32m4 的 VLMAX 分别为 16/32/64。
- A 按三行输出、四列块推进，用 mask_table 和 vext 处理左右边缘；Bopt 按列 VL 分块、两行展开，用 slide 和标量邻居处理边缘。
- A 的九次融合累加权重下标顺序是 `2,5,8,1,4,7,3,6,9`；Bopt 是 `1,3,2,4,6,5,7,9,8`，初值均为 weights[0]。因此不能直接复用旧版同序 FMA 等价引理。
- A 读 zero 行，Bopt 显式生成零；zero 行为零需要用真实 XNNPACK 调用依据约束，不可私自新增条件。
- A 使用传播 NaN 的 NEON min/max；Bopt 使用 RVV minNumber/maxNumber 类语义。A 尾块含 reinterpret、按位 AND，会读取浮点比特。
- 原 harness 比较 RVV 与 scalar 的容差结果，不执行 A；不能作为本任务精确观察关系的等价性证据。

## 可能的反例（尚未复现）

1. 有限 binary32 的不同累加顺序造成舍入差异；先构造小形状与抵消项，在原 A/Bopt 上复现。不能以容差或非负权重条件消除此问题。
2. NaN 输入、计算中产生 NaN、NaN clamp 参数导致 clamp 差异，沿用 P-NaN 流程；记录与已有问题的同类关系。
3. zero 行内容、末行覆盖顺序和边缘窗口，先做代码分析及调用契约核对。可读范围只做静态分析，不做触发异常的实验。

## 复用资产

- 必须引用 `build/e2e3-workers-20261106/intrinsics-v1.5/`；此前旧 v1 路径只用于了解历史设计，不能进入新包。
- 规则工具 `tools/rvv_ptr_lower/rvv_ptr_lower.py` 当前版本 `1.18.0`；NEON 用预处理及 config-neon-xc.json，RVV 用正式配置，钉全部相关哈希。
- 旧包 `build/qcp-kernel-framework/verification/qcp/verified/f32-dwconv2d-chw/`：参考 `spec.c` 的地址/输出框架、`proof/coq/Model.v`、`FmaModel.v`、`TerminalModel.v` 的卷积、融合及滑动模型。旧 intrinsic 合同全部舍弃；旧修复/重构后的整核结果不算新结果。旧 RVV 是 m2、VLEN128，不能直接覆盖 Bopt。
- 复用图评为 low：NEON 兼容大改 156/112 行，旧 RVV intrinsic 覆盖 Bopt 为 0/9。已核对旧 README、VERIFIED、repair.json，存在 helper 抽取和 NaN 修复，不能静默继承。
- 结构模板采用 w22-e3-f32qs8cvt/work/pkg-v3：合同逐字比较及变异检查、call closure、B1 扫描、空目录门禁、partial 非零退出、witness、差分重跑和原程序反例复现。

## 库覆盖与停止条件

v1.5 的三个 RVV 合同头覆盖 Bopt 全部 10 个调用名（含 vsetvl）；A 共 18 个 intrinsic 名，缺少下列三个：

- `vandq_u32`
- `vextq_f32`
- `vfmaq_lane_f32`

其他 15 个名称存在。这里仅确认合同名称覆盖，不声称完成调用闭包、语义或签名审计。缺项详见 `REQUEST-INTRINSIC.md`。

## 第二阶段与预计工作量

1. 已推进至 v1.5 合同覆盖预检，保存可重跑的 `preflight.py`、输入/工具哈希、清单匹配和覆盖结果。
2. 库缺 intrinsic 属于明确停止条件：写 REQUEST 和 REPORT 后停下，等待监督者补库。不得用旧合同、私有合同或 C 改写绕过。
3. 解阻后先原程序差分定位有限值与 NaN 差异，再核对 XNNPACK 调用条件；原版不等价保留主结果，修复变体单列。
4. 接着仅用 v1.18 生成两侧证明单元，先小单元诊断。若出现 QCP-006，提供补丁、等价说明、日志与差分依据，由监督者预审、用户逐个签字；签字前不进包。
5. 证明循环、边界、辅助函数、比较器与非空性，检查 B1 和假设白名单。条件引用 XNNPACK 代码并标 `[VEKTO-C-候选]`；输入输出分离使用 `[VEKTO-C-018]`。
6. 最终 `python3 proof/check.py --jobs 32 --run-dir <空目录>`；每个 coqc 有有限 timeout，单进程不超过 32 GiB，编译前提含 `-ffp-contract=off`，记录完整命令、库/工具 pin。预计超过两小时的完整运行交监督者，不能把部分成功计作 rc=0。

预计：补库之前无需投入整核证明；解阻后差分与生成审计约 1–2 小时，完整新循环证明可能超过两小时，具体取决于反例处理及 QCP 前端。旧资产可省模型设计与门禁结构搭建，不能承诺继承任何整核 VC；节省比例未经对照测量。
