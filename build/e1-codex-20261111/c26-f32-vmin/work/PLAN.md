# c26 f32-vmin 计划（2026-11-29）

已完整读取 BRIEF、E1-COMMON（含追加条款）、E1-BATCH-NSV；后者优先。工作分支 vekto，仅写本 work，不提交，不读 kernels/target。

## 目标与差异
A 是冻结 NEON test_neon：四元素循环及最多三元素尾部，尾部仍读四元素。Bopt 是冻结 RVV test_rvv：LMUL=4，先加载当前块，循环先加载下一块再计算/存出当前块，最后 drain。VLEN 128/256/512 的 VLMAX 分别为 16/32/64。证明必须保留流水结构并允许 RVV 三段 vsetvl 关系，不能固定 vf=min。

主结果预期是原版不等价：单侧 qNaN + 1.0，NEON FMIN 传播 NaN，RVV minimumNumber 返回 1.0。同时覆盖双侧 NaN、sNaN、±0、subnormal、Inf、尾部及 VLMAX 两侧长度。反例必须重新编译原函数体并用 QEMU 跑，不沿用历史证据。

按本批已批准 C-017，另证无 NaN 输入域；不改 A/Bopt，不修 NaN。C-018 输入/输出分离。A 要求两输入有 round_up(n,4) 个可读 float（保守 n+3 也可），仅做代码分析，不做特殊内存实验。n>0，batch=4n，机器地址/容量界显式记录。观察关系为数值相等或双方 NaN，±0 等价；差分日志同时保留位模式。

## 复用
- 强制统一库 intrinsics-v1.7.3，钉 MANIFEST-v173.json、SHA256SUMS 及使用文件。
- 已核查所需 NEON load/min/get_low/get_high/store/store_lane、RVV e32m4 vsetvl/load/min/store 均有合同；还需核对规则工具生成的 copy 与统一库一致。
- 旧 f32-vmin：只借 spec 输入形状、Model.v 中 min 数学证明，不借旧 intrinsic 合同、修复版 RVV 或旧验收结论。
- c14：门禁结构、合同逐字/变异检查、status/partial、QEMU 原函数体差分、NEON X-C 单元生成方式。
- rvv_ptr_lower 当前完整副本 vendor 到 pkg/tools-vendor，哈希固定；只运行包内副本。

## 执行
1. 原版 QEMU 差分及 L1 调用路径记录；原版不等价永远为主结果。
2. 使用规则工具产生两侧 C 单元；注释只增合同/不变量，不修改执行 token。
3. 连接统一库，证明两侧循环/尾部、C-017 lane 桥、比较器及非空见证。检查 call closure、B1、Print Assumptions 白名单，禁战术 timeout。
4. 开发 jobs=8；QCP 64 GiB、coqc 32 GiB 且外层有限 timeout。最终完整门禁 jobs=32，从空目录跑，搬移 pkg 后完整重跑。

预计：复用数学与门禁可省去从零建模；新成本主要是 Bopt 双块流水循环资源不变量与统一库桥接，约数小时，非实测保证。不因工作量停；仅按本批列明的缺库/缺规则、人工兼容签字、未批准修复/无依据条件或单次 >2h 的运行停止。token 由监督者事件流统计，本地不可见。
