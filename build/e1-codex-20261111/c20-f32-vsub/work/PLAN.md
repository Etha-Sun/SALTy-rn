# c20 f32-vsub 计划（2026-11-29）

## 目标与执行依据

已完整读取本任务 BRIEF、E1-COMMON（含追加章节）、E1-BATCH-NSV。以本批补充优先；写完计划直接进入第二阶段，除列明停止条件外不停止。当前分支为 `vekto`，仓库存在大量其他任务的修改，仅写本 work，不提交 git。

目标为冻结 A（SALTy-rn `be16280c7`）与 Bopt（optimized-rvv-kernels `80feb4564`）的整核等价性，分别覆盖 VLEN128/256/512。A、Bopt、harness 的 Git blob 已与配对账本核对，见 `intrinsic-audit.json`；不读取仓库工作树中的 target 源文件。

## A 与 Bopt 的差异、可能的反例

- A 每轮处理 4 个 float，尾部仍载入 4 个元素，再按 2/1 元素存出；Bopt 使用 e32m8、VLMAX 固定主循环和一次动态 VL 尾部。三种 VLEN 对应容量为 32/64/128 个元素。
- 两端均逐元素相减，未发现归约或 FMA 重排。NaN payload/符号及 Inf−Inf 产生的 NaN 是需在原版 QEMU 差分中检查的候选差异，当前没有已复现反例。
- 先保持逐比特观察，不照搬旧包的“双方 NaN 或数值相等”观察关系。若出现 NaN 类差异，保留原版反例，再按已授权的 C-017/C-017b 处理，不改 kernel。
- 使用 C-018 输入输出互不重叠；尾部所需可读范围只作代码分析并显式记入 Require，不做触发异常的实验。A 尾部最多要求额外 3 个 float 的可读空间。具体调用方依据在恢复后核对，不随意继承旧包的长度上界、params 非空等要求。

## 复用清单

1. 必须使用 `build/e2e3-workers-20261106/intrinsics-v1.7.3`。库的 MANIFEST、SHA256SUMS、三个 RVV 合同头和运算清单哈希已记入 audit；正式包 ledger 再钉住这些依赖。
2. 旧 `verified/f32-vsub/spec.c` 的 wrapper/comparator 结构，以及 `proof/coq/QcpVadd/VaddBits.v`、`relations/VaddSegments.v`、`NanBridge/BridgeLogic.v`、`QcpRvv32/RvvLoopModel.v` 等作为数学证明候选。旧 intrinsic 合同不复用，旧成功记录不算本轮证据；旧 fp32_sub/NaN 模型必须与统一库重新对齐。
3. 已查看 c14 `work/pkg/proof/check.py` 的门禁结构：源码身份、重新生成、逐字合同检查、变异负控、调用闭包、假设检查、差分重跑、完整性状态。不能直接沿用其绝对路径或旧库版本。
4. 复用图把 vsub 标为 high。预期可复用循环分段、尾部结构及门禁框架的大部分设计；实际节省尚未测量，不能据此报已完成证明或精确节省比例。

## intrinsic 覆盖与已确认阻塞

A 使用的 7 种 intrinsic 均有统一库合同。Bopt 的 5 种 intrinsic 中，vsetvlmax/vsetvl、m8 load/store 均存在；**`__riscv_vfsub_vv_f32m8` 对应的 `qcp_p_vfsub_vv_f32m8` 在三个 VLEN 头和 rvv_ops.json 中均缺失**。已有 m4 减法合同及通用 `rv_vfsub_vv_list` 数学模型不能替代缺失的 m8 合同。

按 E1-BATCH-NSV 第 3.4 节与 E1-COMMON 统一库规则，写 `REQUEST-INTRINSIC.md` 后停止。不得自己增补合同，也不得将 Bopt 改为 m4 来绕过。

## 恢复后的步骤与工作量

1. 监督者发布并指定带 m8 减法的库后重新检查覆盖、哈希和库语义。
2. 用仓库 Zig 交叉编译冻结原版，QEMU 运行三个 VLEN；覆盖短尾、VLMAX 边界、多轮和浮点特殊值，按位比较并保留原始输出。若存在反例按 L1 分析。
3. 组装可搬移 pkg；冻结源码放 pkg/impl；规则工具整体 vendor 到 pkg/tools-vendor，钉哈希，只调用包内工具。为原版生成 lowering，再适配统一库并完成 QCP/Coq 桥接。
4. 开发用 --jobs 8，最终完整门禁 --jobs 32；QCP 64 GiB/coqc 32 GiB，各进程有限外层 timeout，不用战术 timeout。新 runner 不依赖 /usr/bin/time，资源记录用 Python resource 或 /proc。
5. 分阶段验证通过后从空目录跑完整门禁，并复制 pkg 到不同路径完整复跑；partial 不得返回成功。

库补齐后的预估：差分及门禁适配约 1–2 小时，统一库数值桥接及整核证明约 2–6 小时，属未实测估计。单次命令预计超过 2 小时才交监督者运行；不因累计工作量停止。本轮因确认库缺项在前置审计阶段停止，未启动 QEMU/QCP/coqc。

## 2026-11-29 恢复：v1.7.4

已完整读取 MSG-LIB174 和重新读取 E1-COMMON/E1-BATCH-NSV。v1.7.4 在三个 VLEN 补齐 m8 减法，旧缺项请求已解决。现在复用本批已完成 c19-vadd 的可搬移门禁、NEON 循环/尾部证明和数学分段；RVV 为固定 VLMAX 主循环，需新建其不变量与 VC 证明。

原版差分已在 QEMU 7.2/11.1.3、VLEN128/256/512 运行，均复现 `0x7fc01234 - 0x3f800000` 的 NaN payload 差异：NEON `0x7fc01234`，RVV `0x7fc00000`。采用本批既有 C-017b/C-018 继续条件证明；保留原版逐位不等价为主结果，不修改源码。库改用包内冻结 v1.7.4，并钉住 MANIFEST-v174.json/SHA256SUMS-v174。
