# c24 / E1 f32-vsqrt 计划

日期：2026-11-29。已完整读取 BRIEF、E1-COMMON（含追加章节）、E1-BATCH-NSV；冲突采用后者。写完计划继续做库覆盖核查，已命中明确停止条件，详见 REQUEST-INTRINSIC.md。

## 目标与源码差异

A 是冻结的 be16280c7 NEON，Bopt 是冻结的 80feb4564 最终 RVV；仅使用 impl/，未读取 kernels/target。当前分支 vekto，仓库存在大量无关本地改动，全部保留。三份冻结文件的 SHA256 见 status.json。

A 每次处理 4 个 float，尾部仍读取 4 个 float，按 2/1 lane 写回。Bopt 使用 e32m8，先载入首块，再在 while 中预载下一块、计算并存储上一块，最后 drain；向量赋值 vx = vx_next 需要工具生成 copy 及统一合同。VLEN 128/256/512 的 VLMAX 分别为 32/64/128。证明必须保留流水结构并分别覆盖三种配置。

拟用不变量：0 < vl <= VLMAX、vl <= i <= n；vx 活跃前缀对应 input[i-vl:i]，output[0:i-vl] 已完成。预载下一块后，计算与写回当前块，再更新 vx、vl、i。需要证明 i+next_vl <= n，及 output+i-vl 的地址运算与写回范围。

## 可能的反例与条件

- NaN payload：A 可能保留输入 NaN payload，RVV 为规范 NaN；负数也会生成 NaN。这里只是根据历史模型的候选，尚未在本轮 C/QEMU 复现，不能登记为已建立反例。按批次第 6 节沿用 NaN 裁定，不修代码；若需要条件应考虑 C-017b（计算中无 NaN），仅 C-017 不排除负数 sqrt 产生 NaN。
- 尾部可读范围：A 需要覆盖末尾整块加载，统一以 n+3 个可读 float 作保守合同资源；真实 XNNPACK 依据须在后续从代码核对，不能把 W24 历史报告当新证据。只做代码分析。
- C-018：输入输出互不重叠。batch > 0、batch % 4 == 0，64 位 size_t 范围，默认 RNE、无 flush-to-zero 的浮点环境需显式记录。输出位关系与历史 NaN 观察关系要区分，不自行放宽观察。

## 复用清单

1. intrinsics-v1.7.3：NEON qcpo_vsqrtq_f32、load/store、low/high/lane；RVV vsetvl_e32m8、m8 load/store、copy 合同。MANIFEST-v173.json SHA256：aaec895034abbae96dab3a4edc7fddcbf5a40987087d2ccc7143f0e6cb6bc276。
2. W24 work/proof/bridge/SqrtNeon.v、SqrtNeonFacts.v、SqrtFacts.v 及 NEON VC 方法；其 AVX 比较结论不适用于本题，旧自定义 intrinsic 合同不复用。
3. 旧 f32-vsqrt 包的 spec.c 契约形状、proof/coq/Model.v、Observation.v（sqrt_cross_isa）、KernelFacts.v、NanFacts.v、StoreFacts.v；需要与统一库模型桥接。旧 B0 证明不覆盖当前 Bopt。
4. c14 pkg/proof/check.py 的合同匹配、B1、call closure、witness、assumptions 与差分门禁结构。已发现该历史 runner 含绝对路径、旧库与外部工具依赖，必须依新批次重做路径解析与工具 vendor，不能直接照搬运行。

## 库覆盖与停止条件

v1.7.3 的 rvv_ops.json 和三个 rvv_contracts_vlen*.h 均无 sqrt 条目，缺少 __riscv_vfsqrt_v_f32m8；两处调用见 Bopt 第 46、59 行。禁止在本包自定义合同。按 E1-BATCH-NSV 第 3.4 节写 REQUEST-INTRINSIC.md 后停止，等待统一库补齐；未运行 QCP，未修改 C。

## 补库后执行顺序与工作量

先在原版上用 zig + QEMU 做差分，覆盖特殊浮点位型、尾部、VLMAX 边界、多块及三种 VLEN；保留差异并做 L1 分析。随后 vendor 当前规则工具、用统一库 lowering、复用 NEON 证明并证明 RVV 流水不变量，组装 pkg。开发 --jobs 8，QCP <=64 GiB、coqc <=32 GiB、外层有限 timeout，不用 Coq timeout 战术；资源记录用 Python resource/proc。最终空目录 --jobs 32 全门禁及异路径复制完整复跑。

估计补库后需半日至一日工程工作，单次完整运行是否超过 2 小时待小规模测量，不能据此预先认定。复用可避免重写 sqrt 数学模型和 NEON 尾部证明；节省尚无实测，不能给出实证比例。

## 2026-11-29 v1.7.4 恢复

已完整读取 MSG-LIB174 和全部 E1-COMMON，改用 v1.7.4。原缺项 qcp_p_vfsqrt_v_f32m8 已补齐，旧停止条件解除。两个新身份文件 MANIFEST-v174.json、SHA256SUMS-v174 的 SHA256 及统一库逐文件身份已钉入 pkg/ledger.json。实际已完成原版/生成版 C/QEMU 差分、数学桥接、三种 VLEN 的单元义务与组合规格；最终状态以 REPORT 和空目录完整门禁为准。采用既有 C-017b，不修 NaN 位差异。

## MSG-RESUME-NSV 后的当前阶段

已完整重读共同指令及最新计划/报告。继续采用 v1.7.4；配额口径按最新监督者消息执行。198 条整核/组合义务已在首轮完整运行中闭合，首轮最终库门禁因复制漏掉一个钉住的基线 pyc 而失败；已原样补齐。恢复时无遗留运行进程，新的最终验收目录为 gate-run2/，随后做 pkg-only 搬移完整复验。
