# c21 f32-vmul：v1.7.4 恢复执行报告

## 主结果与当前状态

原版 A/Bopt **逐位不等价**：batch=4、A[0]=0x7fc01234、B[0]=0x3f800000 时，NEON 输出 0x7fc01234，RVV 输出 0x7fc00000。两版 QEMU、三种 VLEN 均复现。该差异属于已裁定的 NaN 类，不登记为新的 XNNPACK bug，也不是旧包“数值相等或双方 NaN”观察关系的反例。没有修改生产源码或修复变体。

完整门禁及仅复制 pkg 的搬移复检均已通过，rc=0。C-017b/C-018 条件下三种 VLEN 的整核 C 层部分正确性与等价性目标已完成；详细范围如下。

## 条件与证明范围

- C-017b：每个有效输入及其乘积不为 NaN。采用本批补充第 6 节及 CONDITIONS.zh-CN.md:90 的既有用户裁定；保留 Inf、有限数溢出、±0 和次正规数，排除 0*Inf 等生成 NaN 的 lane。padding 不受该条件限制。
- C-018：输入与输出分离，不支持原地调用。本包沿用旧 spec 的四缓冲区两两分离内存域，两个输入也互相分离；没有声称覆盖输入彼此重合。
- 每个输入提供 n+3 个已定义可读 float cell，输出各 n 个可写 cell。这沿用历史 spec，并与 c19 模板相同；没有扩展至未定义 padding 的 mixed_full 输入规格。NEON 额外可读范围仅代码分析。
- binary32 RN/RNE、FPCR=0、RVV frm=RNE、vstart=0、小端 LP64。三种 VLEN 128/256/512、SEW32、LMUL8；不声称任意 VLEN，不证明终止性，不观察 fflags/FPSR。
- 输出观察沿用“数值相等或双方 NaN”；条件证明的两侧后置条件给同一 mul_values 列表。编译前提 -O2、-ffp-contract=off、-fno-fast-math 由门禁检查。
- ISA 合同、规则工具及编译器的通用可靠性属于 source-to-model 边界；QEMU 差分是有限证据，不是 ISA 精化定理。

## 复用与新写

复用 c19 已完成包的 NEON 二元算子循环和尾部证明、数组策略、比较器、组合调用、runner 与差分结构；复用其 FloatComm 中的乘法交换律。旧 f32-vmul 包用于规格和结构参考，没有复用旧 intrinsic 合同或 B0 的历史结论。统一库升级为 v1.7.4，已复制包内并钉 MANIFEST-v174.json、SHA256SUMS-v174 及全部文件；规则工具整体复制包内，runner 只调用冻结副本。

新写/适配：乘法模型及 NaN 桥接实例、m8 单循环不变量、RVV 初始/块合并/退出和加载地址化简证明、v1.7.4 增量差分表接入、合同前后置条件变异检查、策略假设审计、ledger 源码身份与可搬移资源记录。
粗估复用省去 60–75% 基础设施与同形 NEON 证明搭建工作；不是受控对照实验，不能作为实测加速比。

## 新运行证据

- original-mul-difftest/status.json：两版 QEMU，8 个配置，每组 97,152 lane；RVV 每组 31,849 个逐位差异，均为双方 NaN，非 NaN 输出差异为零。NaN-DIFFERENCE.json 保存最小见证。
- models-dev/：乘法算术、数组拼接、反例及非空性见证新编译，部分运行退出 3。
- frontend-dev/：全部 profile 前端、B1、合同逐字比较及变异检查通过，部分运行退出 3。
- frontend-dev/neon/try1：60 条义务通过；spec128/try1：21 条义务通过。
- frontend-dev/rvv128/try1、try2、try3：保留全部尝试及逐 VC 命令，最终每条义务至少有一次新编译成功。最终完整门禁将以同一冻结脚本在空目录重新检查全部义务。
- intrinsic-dev/status.json：19 个新生成的硬件/模型检查文件通过、2 个翻位负对照被拒绝，耗时约 210 秒。覆盖原版的全部 7 个 NEON、4 个 RVV intrinsic（三种 VLEN）；普通 agnostic 操作只比较 active lane。

## 重试与纠正

1. 复制 c19 后删除只读库副本目录遇到权限错误；只给本 work 内副本目录增加写权限后完成复制，没有更改外部库。一次未完成适配的差分执行保留在 original-difftest/，它仍是 c19 vadd，不计入本题证据；正式乘法记录为 original-mul-difftest/。
2. RVV 开发驱动最初对安全/纯义务错误使用 left，并把已闭合 tactic 后续步骤写为独立句，导致战术结构错误。依据生成目标改为按义务选择和分号串联；没有修改目标或合同。
3. RVV 加载处改用显式 pointer offset=4*k，再用 quot_mul/rem_mul；store 处使用既有 undef_full_split_to_undef_full，代替盲目的通用自动化。初始化、循环步进和退出使用独立确定脚本。没有战术级 timeout。
4. 补库前的缺项记录保存在 REQUEST-INTRINSIC.md 与 REPORT-initial-library-block.md；v1.7.4 已解决。intrinsic-audit.json 为 v1.7.3 历史记录，不是当前状态。

## 需要监督者、成本与性能

目前没有新增缺 intrinsic、源码修复、工具规则或新公理申请。请按既有 NaN 裁定登记主结果和条件结果。
本轮未做性能测量；生产源码保持原样，不声称新的性能收益。当前接口未提供可可靠读取的 token 总数，交监督者 CLI 台账汇总，不填造数字。命令、耗时和资源读数保存在各次 status.json；开发 launcher 的返回码不作为门禁结论，以逐 VC 记录及最终 check.py 为准。

## 最终验收与搬移复检

`python3 pkg/proof/check.py --jobs 32 --run-dir final-run`：rc=0，passed=true，partial=false，whole_kernel_verified=true；耗时 800.078 秒，子进程最大 RSS 1995704 KiB。

`python3 relocated/pkg/proof/check.py --jobs 32 --run-dir relocated-run`：rc=0，passed=true，partial=false，whole_kernel_verified=true；耗时 867.579 秒，子进程最大 RSS 2000720 KiB。

两次均从空目录重编译依赖、全部 231 条义务并闭合 VC_Correct，通过 25 条策略证明及全部函数的 Print Assumptions 白名单检查、合同逐字比较与变异检查、B1、原版/生成版两版 QEMU 三种 VLEN 差分，以及 19 个 intrinsic 模型检查和两个负对照。两次差分都复现主结果中的原版 NaN 位差异，同 ISA 原版与生成版逐位一致。

搬移时只复制 pkg，799 个钉住文件及 ledger 逐字一致。汇总见 DELIVERY-STATUS.json，完整命令见各运行的 status.json。RSS 是最大子进程统计，不是聚合瞬时内存；每进程上限仍为 QCP 64 GiB、coqc 32 GiB。所有本轮进程已结束，没有留后台任务。

额外只读库拷贝审计：library-copy-audit.json 记录发布 SHA256SUMS-v174 所列 566 个文件全部匹配，并与外部只读 v1.7.4 原库逐字一致。当前合同覆盖见 intrinsic-audit-v174.json；旧 intrinsic-audit.json 仅属于 v1.7.3 的历史缺项记录。
