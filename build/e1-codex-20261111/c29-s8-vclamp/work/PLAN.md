## 完成更新

完整门禁和仅复制 pkg 的搬移复检均已通过，最终结果与条件见 REPORT.md；下文保留计划历史。

## 2026-11-29 恢复更新

已读取 MSG-RESUME-NSV；按剩余额度至少30%的新口径继续。统一库改用 v1.7.4，原缺项已解决。原版反例证据保留，正在完成四个函数体、C 比较器及最终门禁。逻辑长度上界采用 batch≤PTRDIFF_MAX，输入仍要求 batch+7 可读字节，避免不必要地再减7。参数原始 int32 字段在 signed-byte 范围这一条件直接来自 XNNPACK init（src/microparams-init.c:785–795），须作为有来源的候选条件单独记录；不把它藏在 C-019 中。

以下为初始计划：

# c29 s8-vclamp 重建计划（2026-11-29）

已完整读取 BRIEF、E1-COMMON（含追加章节）及 E1-BATCH-NSV；冲突按本批补充执行。实际分支 vekto，工作树有大量他人修改；仅写本 work，不提交。

## 对象与差异

A/Bopt 使用 impl/ 中冻结副本，来源分别为 SALTy-rn be16280c7 和 optimized-rvv-kernels 80feb4564。不读 kernels/target。
A 的 64-byte 主循环先 max 后 min，8-byte 和短尾先 min 后 max；Bopt 全程先 max 后 min，LMUL=8，采用首块预装、下块预取及末块 drain 的流水循环。
原版反例：batch=1，input[0]=0，lo=1，hi=0，A=1，Bopt=0。主结果保留此不等价；条件目标采用 C-019（有符号字节 lo≤hi）和 C-018，不修改 A/Bopt。XNNPACK src/microparams-init.c:785–795 的 s8 init 使用 int8_t 参数并 assert(output_min < output_max)，因此实际 init 取值满足条件。int32 原始字段先截断成 int8，不可直接用原始 int32 顺序替代字节顺序。
内存范围只作静态分析：A 短尾需要最多 7 额外可读字节；输出 n 字节；Bopt 需合法同一输入数组指针差及输入输出分离。

## 复用

1. 统一库固定 intrinsics-v1.7.3，钉 MANIFEST-v173.json；不自行补合同。
2. 旧 verified/s8-vclamp 的 ProgramModel.v、NeonKernelFacts.v 等数学和循环证明仅作参考；旧 RVV 修复及全部旧 intrinsic 合同不用。
3. W12 pkg-v3 的 NEON 字节模型、尾部、C-019 分析和门禁结构；其对端为 AVX2，不能当作 Bopt 证明。
4. c14 f32-vrndne 的 E1 结构及搬移经验；规则工具必须整体 vendor 后钉哈希，禁止复用绝对路径。

## 初步库覆盖与停止点

vsetvl_e8m8、qcp_p_vle8_v_i8m8、qcp_p_copy_vint8m8_t 存在。
初查三个 VLEN 合同头缺 qcp_p_vmax_vx_i8m8、qcp_p_vmin_vx_i8m8、qcp_p_vse8_v_i8m8；现有 vv/tu 或 unsigned store 不能自行替代。第二阶段先复现原版 C/QEMU 反例和条件域差分，完成精确覆盖检查；若确认缺项，写 REQUEST-INTRINSIC.md 和 REPORT 后按本批停止条件交接。

## 执行与预计工作量

写完本计划直接继续。QEMU AArch64 跑原版 A，RVV 跑原版 Bopt，VLEN=128/256/512；覆盖 1/8/64 尾部、VLMAX 及双 VLMAX 边界、合法参数和反向参数。测试不是证明。
库齐备后做确定性 lowering、流水循环不变量、桥接与完整门禁；开发 jobs=8，最终 jobs=32，QCP≤64GiB、coqc≤32GiB、进程外 timeout。最终空目录验收并搬移复跑。
预计差分/缺项审计约半小时，库补齐后的整核证明约数小时（非实测）；单次超过两小时命令交监督者。复用可避免重建 NEON 尾部及 clamp 数学模型，节省量无受控测量。
