# c23 f32-vdiv 执行计划

2026-11-29。已完整读取本任务 BRIEF、E1-COMMON 全部追加章节、E1-BATCH-NSV；以本批补充为冲突时优先依据。已读取项目 handoff 要求的 Introduction V2、实验设计、执行规范和配对审计。实际分支为 `vekto`；只写本 work，保留仓库其他人的改动，不提交 git。

## 目标和代码差异

A 为 `keaganchern/SALTy-rn@be16280c7` 的冻结 NEON；Bopt 为 `keaganchern/optimized-rvv-kernels@80feb4564` 的冻结最终 RVV，均取本目录 impl。源码哈希及合同覆盖见 intrinsic-audit.json。A 与旧 f32-vdiv 包的 impl/testNEON.c 逐字一致（本次实际比较）。不读取仓库 kernels/target。

A 每轮读、除、写 4 个 float；尾部仍读取 4 个 float，按 2/1 个元素存储。Bopt 使用 e32m4，VLMAX 分别为 16/32/64；先装载一块，以 va/vb 保存待处理块，while 中提前装载下一块再计算当前块，最后输出寄存器中的末块，再处理动态 VL 尾部。必须为待处理块、已输出前缀、输入指针位置建立流水循环不变量，不能沿用旧 m8 循环的证明结论。

## 可能差异及合同边界

- 未发现控制流层面的明确反例；目前没有已复现反例，也未证明等价。
- 原 harness 只测 64 元素，且主动避开零除数，覆盖不足。恢复后需测 n=1..各 VLMAX 边界、两块/三块前后、不同余数，确认流水和尾部。
- 差分应保留逐位结果，覆盖 NaN payload/sign、sNaN、±0、±Inf、次正规数、0/0、Inf/Inf、零除数及溢出/下溢。若出现 NaN 类差异，按批次第 6 节采用已有 C-017/C-017b 政策，保留原版差异，不改 C；条件选取需覆盖产生 NaN 的中间运算，不能仅检查输入非 NaN。
- 共同内存前提为正 batch、4 字节倍数、两个输入具有 NEON 尾读所需可读范围、输出 n 个元素可写，输入和输出不重叠 [VEKTO-C-018]。输入互相是否可别名由实际分离逻辑表示明确记录，不静默新增条件。内存范围只做静态分析。
- 不自动照搬旧包的浮点观察关系（旧包数值相等或双 NaN、合并 ±0）；新结果需明确位相等与条件结果的区别。除法顺序相同但不据此宣称 ISA 逐位等价。
- 固定 RNE、禁 fast-math，`-ffp-contract=off` 等编译前提进入 ledger 并门禁检查。终止性、真实指令与模型、编译器可信边界分别声明。

## 复用清单

所有路径相对仓库根目录。

1. 必须使用只读 `build/e2e3-workers-20261106/intrinsics-v1.7.3/`，在 ledger 固定 MANIFEST-v173.json 及相关文件 sha256。当前 manifest 哈希为 `aaec895034abbae96dab3a4edc7fddcbf5a40987087d2ccc7143f0e6cb6bc276`。
2. 旧 `build/qcp-kernel-framework/verification/qcp/verified/f32-vdiv/`：参考 spec.c 的规格分层、proof/coq/QcpVadd/VaddBits.v 中 fp32_div 定义、relations/VaddSegments.v 中 length/split/nth 引理、NanBridge/BridgeLogic.v 和 NEON 循环/尾部解法。只复用适用的数学引理和方法，旧 shim/intrinsic 合同全部弃用；旧 .vo/status 不算新验证。
3. `research/project-plan-20261102/E1-PROOF-REUSE-MAP.zh-CN.md:134` 将本项列为 high；实际 A 字节比较已确认。原模型使用 fp32，新库以 list Z 位表示，需建立桥接或改用库现有除法模型，不能假设接口相同。
4. `build/e1-codex-20261111/c14-f32-vrndne/work/pkg/` 的 proof/check.py、difftest/run_originals.py 作为结构模板，参考原函数体交叉编译、QEMU 三 VLEN、合同逐字及变异检查、call closure、partial/status/assumptions 门禁。已查看模板，发现其 ROOT/LIB/TOOL 为绝对路径且是旧库版本，不能直接复制为新 runner；必须改成可配置依赖定位和包内工具。
5. 把当前 `tools/rvv_ptr_lower/` 整体复制入 pkg/tools-vendor，固定每个文件哈希，仅调用副本；不依赖目录深度符号链接。

预计主要复用逐元素数学引理、NEON 解法及门禁框架；新写 RVV 流水不变量、库模型桥接和可搬移 runner。复用节约预计超过一半框架编写量，但没有受控成本实验，不能当作实测比例。

## 库缺项（本轮停止条件）

已对源码直接调用逐项检查：所有 7 个 NEON intrinsic 和 RVV 的 load/store/vsetvl/vsetvlmax 在库中存在；唯一缺项为 `__riscv_vfdiv_vv_f32m4` 对应的 `qcp_p_vfdiv_vv_f32m4`，三个 VLEN 合同均缺。现有除法只有 f32m2，不能改 Bopt 为 m2、拆分向量或在本包自定义合同。详见 REQUEST-INTRINSIC.md。

## 恢复后的顺序、资源及工作量

1. 监督者补库后固定新版本及 manifest/hash，先重做 coverage；不要修改 v1.7.3 原目录。
2. 先 QEMU 执行冻结原函数体差分，再做 L1 可达性分析（若有反例）。必要语义修复须先写 FIX-PROPOSAL 待批准。
3. 规则工具 lowering，证明 A 和 Bopt 共用规格、三 VLEN、策略可靠性及比较器/封装闭合；检查所有辅助函数及工具生成 copy 体。
4. 分阶段开发 `--jobs 8`，QCP 每进程 64 GiB、coqc 每进程 32 GiB，外层有限 timeout，不用 Coq tactic timeout。资源记录用 Python resource 或 /proc，不依赖 /usr/bin/time，不自行替代它。
5. 完整组装 pkg（冻结原版也放包内），从空 run 目录执行 `python3 proof/check.py --jobs 32 --run-dir <empty>`；部分结果必须非零。再把 pkg 复制到另一路径，跑完整搬移门禁。
6. 预计补库后需数小时工程工作（未实测）；任何预计单次超过 2 小时命令交监督者。工作量本身不是停下理由。

本计划写完不等待一般计划审批；当前仅因明确的统一库缺 intrinsic 条件停止，不进入无合同的证明。

## 2026-11-29 v1.7.4 恢复

已完整读取 MSG-LIB174.md 并重读 E1-COMMON 与本批要求，改用 v1.7.4，钉 MANIFEST-v174.json、SHA256SUMS-v174 和完整包文件。原 m4 除法缺项已解除。新发现同批 c19 f32-vadd 已完成，可复用其可搬移门禁、数学和内存引理、比较器及策略；除法保持确定性操作，不复用加法交换律。原版 QEMU 差分两版本/三 VLEN 已复现 NaN payload 位差异；继续 C-017b/C-018 条件整核证明，原版不等价为主结果。

## 最终状态

已按 MSG-RESUME-NSV 继续完成：原版 NaN 位反例在两版 QEMU、三 VLEN 下复现；C-017b 与报告所列内存范围内的三 VLEN 整核条件证明完成。完整门禁与仅复制 pkg 的搬移复检均 rc=0，336 个义务闭合。最终证据见 REPORT.md 与 DELIVERY-STATUS.json；原缺库停止状态仅为历史。
