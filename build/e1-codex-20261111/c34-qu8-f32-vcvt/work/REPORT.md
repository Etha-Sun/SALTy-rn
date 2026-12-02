# c34 qu8-f32-vcvt 交付报告（v1.7.5）

2026-11-30。原路径与仓库外搬移两次完整门禁均已通过：rc=0、passed=true、partial=false、whole_kernel_verified=true。没有验证任务遗留。

## 结论与主结果

冻结原版 A 和最终 Bopt 在不约束 int32 zero_point 的裸接口上不等价。三个 VLEN 的新鲜 QEMU 执行均复现：batch=1、input[0]=0、zero_point=256、scale=1，A 输出 -256（c3800000），Bopt 输出 +0（00000000）。该例是定义良好的 C 调用；A 的 INT32_MIN 取负问题不是这份反例的依据。

在已批准 C-007（uint8 零点）、C-018 及 spec.c 显式内存/容量前提下，VLEN128/256/512 的原版整核条件等价已在两次完整门禁及仓库外搬移复现通过。观察为数值相等或双方 NaN，合并正负零；不是位等价。scale 覆盖全部 binary32，没有新增 C-017/C-017b、有限或正 scale 条件。这个观察沿用旧 qu8 规格与 c33 的共同观察桥接，不能用于声称任意读取 NaN payload/零符号的消费者均可替换。

没有改 A/Bopt，没有修复变体、私有 intrinsic 合同、新公理或 git 提交。以前的库缺项已由 v1.7.4/v1.7.5 解决，本轮没有继续以历史缺项为由停工。

## 身份与可复现性

| 对象 | 冻结身份 | SHA256 |
| --- | --- | --- |
| A 原始 NEON | SALTy-rn be16280c7812a7459c26c3ce82a47339a3d07718 | eaeb29597359201f0e2e13a964c0e883f08af9120ae4ee95360a96cadfbe8fd1 |
| Bopt 最终 RVV | optimized-rvv-kernels 80feb4564cb470de301062109b6f89db672bdf9d | 448b67ec6e14d4b4d6ac76a06b311affcd434e1c7578bf9448125609d203ff0f |
| 统一库清单 | MANIFEST-v175.json | b7bd75d36513ed792e023ff1dd39e20bf9d726785d41f856addc1230f1c73bea |

原件和上游 harness 在 pkg/impl。统一库完整副本在 pkg/contracts/intrinsics-v1.7.5；ledger 钉住 MANIFEST-v175.json、SHA256SUMS-v175、官方源清单和包内文件哈希。规则工具完整 vendor，固定 v1.23.10，其 rvv_ptr_lower.py 与本轮仓库版本逐字相同。check.py 只调用包内工具，不依赖活跃工具源码路径。外部 QCP/Coq、编译器、QEMU 等另钉文件哈希。

生成器只向工具产物加入证明合同、不变量和 ghost 绑定；每次检查移除注释后的函数体 token 与工具输出一致。NEON 用模板的 parse-only 声明预处理路径，RVV 保留双 VLMAX 主循环和一般 vsetvl 尾循环，未将向量代码改成标量。

## 条件、调用依据与证明边界

- [VEKTO-C-007] 0≤zero_point≤255。固定 XNNPACK@867d5a344 的 src/tensor.c:72–80 检查 quint8 范围，src/tensor.c:332 等调用该检查；src/subgraph/unary.c 传递输入量化参数，src/operators/unary-elementwise-nc.c:275 将其交给 init，src/microparams-init.c:1267–1276 复制零点和 scale，unary-elementwise-config.c:3115–3181 接入该 init。源快照与哈希在 pkg/evidence/xnnpack-867d5a344，审计说明在 evidence/L1-C007.md。本快照 init 接收量化参数结构，不把早期“init 参数类型为 uint8”概述当作当前源码事实。C-007 限定经过相应检查的调用设定，不声称任意裸调用自动满足。
- [VEKTO-C-018] 输入和输出分离；组合规格的两份输出也分离，参数字段与数组资源所有权相容。
- batch>0、batch≤4611686018427387903，对应 64 位 float 输出对象字节容量；输入 batch+7 个可读 uint8 字节，输出各 batch 个 float 容量。额外 7 字节来自 A 的尾部 8 字节载入，只作静态可读范围分析，未做内存异常实验。
- 固定 RVV VLEN128/256/512，RV64 V1.0、vstart=0、frm=RNE；NEON FPCR=0。vf 是满足合法 vsetvl 关系的全称函数参数，没有写成新 Parameter/Axiom，也没有固定为 min。采用 avl0 命名合同属于库的语义接口选择，不排除 batch=1 等小批量。
- 编译包含 -ffp-contract=off、-fno-fast-math；门禁检查相应命令行。

结论是相对于钉住 intrinsic 合同、QCP C/地址内存模型和标准白名单假设的 C 层部分正确性。没有声称终止性、编译器或完整机器码/ISA 端到端正确性。原生差分是模型与接口的辅助证据，不能替代全输入证明。Coq 的非空数据见证与真实分离 C 对象调用均检查，不将其夸称为任意抽象地址模型中完整堆可满足性证明。

## 整核门禁与实验记录

NEON 339 项、每个 RVV profile 61 项、每个规格/比较器单元 19 项，共 579 个必需 VC 字段（含 profile 重复）。所有字段编译并装配对应 VC_Correct，再逐项用完全限定名 Print Assumptions 审计。新鲜编译当前模型/策略源码，不使用历史 .vo 或生成的 Admitted stubs 作为证明。

完整门禁通过的项目包括：起止包身份检查；工具 lowering 与 token 检查；七个 C 单元的 QCP 重生与全字段证明；策略可靠性；假设白名单与禁用地址公理检查；B1 扫描；caller/callee 与 intrinsic 合同逐字比较和实际变异拒绝；调用闭包；数学与非空见证审计；原版反例/条件差分；两侧 lowering 和真实 copy 宏体差分；intrinsic 对新生成 Coq 数据的比较；真实比较器体及见证调用；编译前提。

每个 VLEN 的原版差分为 3,276 组，C-007 内检查 372,463 个输出元素，无所选观察关系差异。原域不等价案例各 504 组，保留首个 zp=256 反例；NaN payload 位差异另有记录，不作位等价宣称。实际输入/参数与边界保持还保留上轮大规模开发差分 evidence/difftest-v174，不能用它代替本轮门禁现场执行。

相关 intrinsic 差分包括既有 NEON 表的 24,176 项（含不同内存视图），分别 O0/O2 执行；8 项 RVV 入口的三个 profile、两版 QEMU 和全一 agnostic tail 配置，以及实际工具生成 copy 体。39 份 Coq 数据检查现场生成并编译。新 NEON reinterpret 另运行 v1.7.5 additive 门禁：8,328 用例、66,624 lane，覆盖全部 65,536 lane 位模式，两版 QEMU 逐比特比较、变异负对照及三 profile caller 检查。该子入口预期 rc=3，表示其公开 partial 模式；主门禁核实其成功，并未把任何 partial 运行当作整核通过。

比较器执行 pkg/spec/compare.c 的真实函数体，393 个测试由新 Coq 数据复核。qcp_copy_*、qcp_p_copy_* 在证明中引用统一库合同，原生差分执行工具实际生成的体，无 harness 私有重定义。

| 完整新鲜运行 | rc / whole_kernel_verified | 墙钟秒 | 子进程 user / system 秒 | 最大单子进程 RSS GiB |
| --- | --- | --- | --- | --- |
| final-v175 | 0 / true | 1218.538 | 7118.572 / 610.858 | 1.965 |
| final-relocated-v175 | 0 / true | 1065.998 | 6842.761 / 591.804 | 1.968 |

开发 jobs=8，完整门禁 jobs=32；QCP≤64GiB、coqc≤32GiB，有限外层 timeout，无 Coq 战术级 timeout。资源使用 Python resource，不依赖 /usr/bin/time；上表 RSS 是最大单子进程值，不是并发总内存。完整命令、每步 rc、墙钟、限制和日志均在各 run 目录。只有完整门禁允许 rc=0，--stage 调试路径固定非零；历史成功记录不参与判定。

首份运行命令：python3 pkg/proof/check.py --jobs 32 --run-dir final-v175。搬移只复制 pkg 到 /tmp 独立路径，通过 VEKTO_QCP_HOME / VEKTO_ISA_TOOLS 指明相同外部工具；命令与副本路径见 evidence/relocation.json。已有 run 目录不能复用，复跑请指定新空目录。

## 复用、新增与成本

主要复用新完成 c33 包的内存/列表方法、浮点 NaN 观察桥接、比较器、策略及门禁骨架；参考 c14/c16 的前端与门禁经验、旧 qu8 包的语义分析。c33 的已证明结论不直接计入本题；未复用它的 signed 算术结论或不同 RVV 循环证明来替代本题义务。

本题新增/适配 unsigned8→signed16 数学对应、NEON 双 reinterpret/宽加列表桥接、unsigned 内存和布局、双 VLMAX 主循环及 strip-mining 尾循环证明、调用覆盖、C-007 当前快照依据和相关差分。浮点观察/多数内存证明与框架的复用预计省去至少数小时重复开发；没有受控对照，不能报实测节省比例。精确 token/API 费用及模型/排队分摊无法观测，记未知，不记零。最终完整运行资源已单列；不将并发开发记录简单相加为墙钟总工期。没有性能测量，不从 QEMU 正确性运行推断速度收益。

## 重试与需要监督者

历史两轮分别因 RVV 三项合同、NEON reinterpret 缺项停止，原报告/请求保存在 evidence/history-v174 与旧审计文件。本轮 v1.7.5 已解除这些阻塞。

开发阶段失败与纠正：NeonLists 展开缺少 vld1_u8 的别名定义；Numeric 中可转换定义上的冗余 rewrite；vsetvl 需显式 where(avl0) 选择命名合同；四个 RVV 循环义务需按本题双 VLMAX/单块尾部重新拼接；NEON donor 的特殊义务编号由 126 移到 142，误套脚本及一次 intro 后清变量失败均保留，随后按目标选择脚本；差分 parser 误将 volatile 认成 intrinsic、以及 vsetvlmax 没有 vl 字段的元数据处理均已修正。未通过改 C、加公理或缩域解决这些问题。

目前没有新的补库、工具规则或源码修复请求。两次完整门禁均未出现 QEMU7.2 -11，无需因模拟器异常重跑。现交监督者审阅原版反例、已批准条件及数值/NaN 观察边界；没有新的裁定请求。

最终 ledger SHA256：0e3ea6a441c4bb5f21a9bbe63e8fd3978c5ad194254de5193b29ac418e40d0e4。运行资源/完整入口命令汇总在 evidence/replay-summary.json，原始 status/合同审计/B1 快照在 evidence/final-v175 和 evidence/final-relocated-v175。搬移副本仅复制 pkg，位于 /tmp/c34-v175-relocated-2a3q48h2/pkg；未携带 work/impl 或开发产物。

开发目录包含续作与失败尝试，初次 pending 状态不代表最终交付；以两次新鲜完整 status 为准。失败原因和独立重试摘要保留于报告及 dev 日志，部分开发日志为续作路径，不据此声称精确累计工期。

交付定稿 UTC：2026-11-30T14:37:41.168244+00:00。仅修改当前 work，未提交 git。
