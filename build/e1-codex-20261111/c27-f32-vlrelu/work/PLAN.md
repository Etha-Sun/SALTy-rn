# c27 f32-vlrelu 计划（2026-11-29）

已完整读取 BRIEF、E1-COMMON（含追加章节）、E1-BATCH-NSV；冲突处采用新服务器补充。已读论文交接及其前四项阅读材料、复用图本 kernel 条目、W02 模型及门禁入口、c14 门禁入口和旧包说明。当前分支 vekto；共享仓库已有大量他人修改，只写本 work，不提交 git。

## 对象与差异

- A：SALTy-rn@be16280c7 的冻结 NEON，`impl/f32-vlrelu.A-neon.c`。
- Bopt：optimized-rvv-kernels@80feb4564 的冻结 RVV，`impl/f32-vlrelu.Bopt-rvv.c`。
- 文件 SHA256 及统一库 manifest/合同 SHA256 见 `intrinsic-audit.json`。
- A 每轮四个 float，先乘 slope，再按输入的有符号整数位模式是否小于零选择乘积或原输入；尾部读四个 lane，只存 1–3 个。
- Bopt 使用 e32m8，VLMAX 在 VLEN128/256/512 分别为 32/64/128。两块展开，最后不足整块时重复处理末尾完整块；短输入用 vsetvl。按相同的符号位生成掩码，masked-undisturbed 乘法保留非负输入。
- 两侧都对 -0 和负 NaN 选择乘法；不能把它们改成浮点 x<0 比较。A 会计算未选中的乘积，Bopt 不会；本任务只观察输出，浮点 flags/traps 不在拟定范围。

## 潜在差异和合同边界（尚未经测试）

NaN 传播/位模式可能不同，按既定 C-017/C-017b 处理，保留原版反例；不能据静态分析宣称等价。0×Inf 可在无 NaN 输入时生成 NaN，故 C-017 未必足够。检查正负零、次正规数、无穷及 slope 的符号/特殊值。原 harness 只比较 RVV 与 scalar，固定长度 64、slope=0.25，不能直接充当 A/Bopt 差分证据。

使用 [VEKTO-C-018] 输入输出分离，使重叠末块重算仍读取原输入。A 的尾部四 lane 可读范围用 Require 表达，仅代码分析，不做触发异常的实验。size_t 的循环加法上界应由 batch/4 及固定 VLMAX 推导，不自行缩域。

## 复用清单

1. 必须使用 intrinsics-v1.7.3，manifest SHA256 已记录；合同不得在包内补写。
2. W02 `e3-22-v3` 的 `LreluNeon.v`、`LreluNeonFacts.v`、NEON VC 生成/证明方法及 witness 可作为参考；其 A 是 u8 展开，不是本题四 lane 原件，不能直接继承整核结论。
3. 旧包 `proof/coq/Model.v`、`RvvModel.v`、`RvvPrimitiveMask.v`、`RvvPrimitiveReinterpret.v` 的数学思路可复用。旧包 fp32_mul 的 NaN 模型不忠实，不能复用旧 intrinsic 合同或直接当统一库桥接定理。
4. c14 的 spec/impl/proof 分离、合同门禁和桥接结构可复用；其 runner 有绝对路径和旧库，不照搬。新包须 vendor 当前完整规则工具并钉哈希；资源记录使用 Python resource 或 /proc，不依赖 /usr/bin/time。

## 缺项与执行顺序

已对三份 RVV 合同逐一检查：7 种原版 intrinsic 中 5 种存在，以下两种均缺失：

- `__riscv_vmslt_vx_i32m8_b4`
- `__riscv_vfmul_vf_f32m8_mu`

详见 `REQUEST-INTRINSIC.md`。按本批第 3 节停止条件，写完计划继续进行了第二阶段入口的合同审计，确认缺库后停止；不构造自定义合同，不换等价 intrinsic 绕过缺项。

补库后：先原件 QEMU A/Bopt 差分（覆盖三种 VLEN、各块长边界和特殊浮点值），若有反例做 L1；再工具 lowering、统一库数值桥、NEON/RVV/spec VC 和可靠策略；最后组装 pkg，开发 --jobs 8，完整门禁 --jobs 32，复制到另一目录完整复检。每个 QCP ≤64 GiB，每个 coqc ≤32 GiB，外层有限 timeout，不用战术级 timeout。

## 工作量预估

补库前只做审计与交接。补库后预计需数小时的差分、桥接及 VC 适配；重叠末块的 full→undef/frame 和统一库 NaN 关系是主要未知。此为估计而非运行测量；单次命令若预计超过两小时交监督者。现有模型预计能省去大部分逐 lane 建模，但没有受控测量，不能量化节省百分比。

## MSG-LIB174 续做

已完整重读共同要求和新批次补充，改用只读 v1.7.4。两项缺项及只读实参别名支持均已核对。已钉 manifest/SHA256SUMS-v174；已完整 vendor 当前规则工具。已继续原版三种 VLEN 差分、最小 NaN 位反例、原版与 lowering 逐位比较，以及 QCP/Coq 阶段。本节更新取代此前因 v1.7.3 缺库停止的执行状态。

## 完成记录（2026-11-30）

原版 NaN 位反例保留；C-017b/C-018 条件部分正确性在三种 VLEN 下完成。最终本地 runs/full-v174-04 与搬移复检（摘要归档 runs/relocated-v174-04）均为 --jobs 32、完整 rc=0。331 个函数体/组合义务及策略、假设审计、native 差分、原版反例和七组内存见证均通过。包内运行缓存问题已修正，所有钉住文件运行前后相同。交付说明与边界见 pkg/README.zh-CN.md，完整报告见 REPORT.md。
