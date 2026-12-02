# c08 / E1 qs8-vadd-minmax 计划

## 2026-11-12 恢复更新

已完整读取 MSG-03b-v16 和最新 E1-COMMON，改用发布的统一库v1.6，清单哈希已核对。旧RVV缺口已闭合，不再因库缺项停下。真实init+QEMU已确认原版不等价；原件及规则输出均已做差分，具体模型反例也fresh编译通过。实际NEON lowering为重复vext输入自动插入copy，所以无需same新合同或alias新规则。当前需要监督者提供输出零点后移的**语义修复生成流程**，细节见REQUEST-TOOL.md；不能将该修复冒充语义保持适配。pkg为部分反例证据包，checker必须返回partial非零，尚无Bfix或整核等价证明。以下保留初始计划的历史判断，当前状态以本节和REPORT为准。

2026-11-11。已完整读取 `../BRIEF.md`、`../../E1-COMMON.zh-CN.md`（含末尾补充），并读取项目 handoff 及其前四项材料。BRIEF 的“写完不用停”覆盖共同文件中较早的第一阶段暂停要求；共同文件明确列出的库缺 intrinsic 停止条件仍适用。

## 目标与边界

- A：`keaganchern/SALTy-rn@be16280c7` 的原始 NEON，使用本目录 `impl/qs8-vadd-minmax.A-neon.c`。
- Bopt：`keaganchern/optimized-rvv-kernels@80feb4564` 的最终 RVV，使用本目录 `impl/qs8-vadd-minmax.Bopt-rvv.c`。来源由任务说明给定，本轮记录本地 SHA256，尚未独立比对上游 git blob。
- 三种 VLEN：128/256/512；输出逐 int8 字节精确相等。
- 保留原件，不读 `kernels/target/`，只写本 work，不提交、不启动其他 worker。
- 输入可读范围按 A 的 8 字节窗口分析，至少 round_up(batch,8)；输出 batch 字节；采用用户已定 [VEKTO-C-018]，只读输入之间是否允许别名需合同忠实表达，不擅自增加互斥要求。内存范围只分析，不做触发异常实验。
- 统一库必须用 `build/e2e3-workers-20261106/intrinsics-v1.5/`；规则工具当前 `rvv_ptr_lower 1.18.0`。新证明配置 jobs=32，coqc 有限 timeout，单进程不超过 32 GiB。

## A / Bopt 差异及反例方向

1. A 以 `(a-azp)*am+(b-bzp)*bm` 的 int32 向量回绕结果做 `vrshlq_s32`，再饱和到 int16、饱和加输出零点、饱和到 int8、夹取。
2. Bopt 把 `(int64_t)ozp << shift` 折进偏置，再转换到 int32，通过 vmadd/vmacc 回绕，最后 `vnclip` RNU 右移并饱和。输出零点提前折入可改变回绕行为，即使参数来自 init 也需要检查，不能沿用 W25 的等价结论。
3. 静态候选（未执行）：a=b=azp=bzp=0，am=bm=2^20，shift=30，ozp=4，输出范围 [-128,127]，bias=2^29。A 预期输出 4；Bopt 的 64 位偏置为 2^32，在常用目标的 int32 截断行为下变为 0，预期输出 0。取输入 scale=2^-10、输出 scale=1 即可在 init 算术上得到这组乘数/shift；仍需实际调用链和 QEMU 复现，不能标为已确认反例。
4. Bopt 的负输出零点左移涉及 C 有符号移位定义域；raw shift 的任意 int32 域还涉及取负、移位控制差异。先查真实 init 域，不能以“无回绕”条件排除合法输出零点。
5. A 主循环 16 元素及 8/4/2/1 尾部，Bopt VLA；活跃 lane 数为 VLEN/4，即 32/64/128，三种都要证。

## 复用

| 来源 | 拟复用 | 必须重做 |
| --- | --- | --- |
| 旧 `verified/qs8-vadd-minmax` | `proof/coq/ShiftFacts.v`、`ControlFacts.v`、模型/尾部/整数证明思路，原反例分类 | 不复用旧 intrinsic 合同，不继承修复后旧版本结论 |
| W25 `w25-e3-qs8vadd/work/pkg-v2` | `proof/bridge/ElemBridge.v` 的有界累加和舍入引理、NEON 块/尾部处理、门禁变异设计 | 对接统一 NeonLib；Bopt 偏置算法是新目标，AVX2 结论不能直接迁移 |
| W22 `w22-e3-f32qs8cvt/work/pkg-v3` | `proof/check.py` 的空目录、status、partial 非零、合同逐字比较、closure、witness 结构 | 三种 VLEN 的本题单元与完整 VC |
| 统一 v1.5 | NEON 合同、NeonLib、RVV 类型/合同/模型的现有资产 | 当前 RVV 所需 12 个 intrinsic 全缺，必须由监督者补库 |

复用图给出 8/10 作为事前评估；本轮仅完成评估，实际节省时间无对照数据，不编造比例。旧包仍含历史 16-worker 记录，不改历史记录，新 runner 用 32。

## L1 依据与后续顺序

已定位固定 XNNPACK `src/microparams-init.c:884-935`：shift 12..30，|am|、|bm|<=2^21，bias 初始化关系、输出零点来自量化参数，初始 clamp 为 [-128,127]。`src/configs/binary-elementwise-config.c:1253` 起多条分支使用这个 init。W25 REPORT 明确更正过“shift 超范围必有反例”的说法，不能照抄错误描述。[VEKTO-C-候选] 可以忠实采用 init 像，不能额外假定 `ozp*2^shift` 在 int32 内。

恢复后先用未改原件做 QEMU 原版反例及正对照（含真实 init），VLEN 128/256/512；再判断 L1 不可达条件或 [VEKTO-V-候选] 修复。修复必须由规则工具生成，缺修复规则再按规则停止。随后组装 pkg，先小单元、再整核，最终从空目录运行 `python3 proof/check.py --jobs 32 --run-dir <空目录>`；预计超过 2 小时的完整运行命令交监督者。

## 当前缺口与工作量

统一库 v1.5 三种 VLEN 均缺全部 12 个 Bopt intrinsic，且缺 `vint8m2_t`、`vint16m4_t`、`vint32m8_t`。详细清单及建议语义在 `REQUEST-INTRINSIC.md`。这已触发共同要求明确的停止条件，先提交本计划和请求，停止 QEMU/证明工作。库补齐后的实际耗时受 Bopt 修复与整核 QCP 规模影响；参考 W25 完整门禁约 3.6 小时，本题不承诺两小时内闭合。
