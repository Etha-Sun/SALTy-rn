# qu8-rsum 复用评估与执行计划

日期：2026-11-29；分支：vekto。完整读取 BRIEF、E1-COMMON 全部追加条目、E1-BATCH-NSV；冲突采用本批补充。只写当前 work，不提交 git，不读取 kernels/target。

## 对象与差异

A：impl/qu8-rsum.A-neon.c，来源 be16280c7；Bopt：impl/qu8-rsum.Bopt-rvv.c，来源 80feb4564。冻结文件哈希见 intrinsic-inventory.json。
目标为 AArch64 NEON 对 RVV VLEN128/256/512，观察结果是 uint32 位精确相等：初始 output 加全部 batch 个 uint8 输入之和，模 2^32。不沿用旧 B0 的证明结论。

A 每 2048 字节用 8 个 uint16 lane 做相邻两字节归约，再汇入 4 个 uint32 lane；尾部从 32 字节常量掩码表选择 16 个字节，屏蔽多余输入。A 尾部需要最多额外 15 字节可读范围，仅代码分析，不做保护页实验。
Bopt 用 e8m2 的 VLMAX（32/64/128），每块 252 个向量，四路软件流水和 uint16m4 累加，逐路宽化归约到 uint32m1 的 lane 0；余块最多 251 个完整向量，最后用 VL 处理不足一向量的输入。

## 风险及候选反例

静态分析尚未发现数值反例；不是已验证等价。A uint16 lane 上界 128*2*255=65280。Bopt 大块每路 63 次累加，上界 16065，余块上界 251*255=64005，均不发生 uint16 回绕。uint32 累加及写回允许标准无符号模回绕，不应加无溢出前提。
后续差分重点：n=1/15/16/17、2047/2048/2049、VLMAX 邻界、252*VLMAX 邻界、多个大块；全 255、交替、随机；output=0/UINT32_MAX/边界值。原 harness 只测 64 字节，覆盖不足，需另建直接 include 冻结原函数体的宿主测试。
内存采用 C-018 输入输出分离；尾部可读范围写入合同。不得机械继承旧包 n<=UINT64_MAX-15 为新增输入域条件，需要结合对象长度和指针合法性准确表达。

## 复用清单

- 必须使用 intrinsics-v1.7.3，钉住 MANIFEST-v173.json（哈希见 inventory）；不复用旧 intrinsic 合同。
- 旧 verified/qu8-rsum：spec.c 的模和定义；proof/coq/Model.v、IntegerFacts.v、PrefixFacts.v、VectorFacts.v、NeonFacts.v、NeonTailFacts.v、NeonProgramModel.v、ProgramFacts.v 的归约思想和引理。逐文件适用性待核实。旧逐字段寄存器证明不能直接覆盖统一数组库，旧 RVV 是 B0。
- c14-f32-vrndne/work/pkg/proof：check.py、contract_gate.py、gen_*_unit.py 的门禁结构；c10-qu8-rdsum 的整数归约与调用闭包结构。旧 runner 的 16 GiB/512 GiB 静态预算不能照搬本批。
- 当前 tools/rvv_ptr_lower 整体 vendoring 到 pkg/tools-vendor，钉哈希，只调用包内副本；尚未执行 lowering。

## 库缺项（已核实）

NEON：vpadalq_u8、vpadalq_u16、vmulq_u8、vaddvq_u32。
RVV（三种 VLEN 全缺）：__riscv_vwaddu_wv_u16m4、__riscv_vwaddu_vx_u16m4、__riscv_vwredsumu_vs_u16m4_u32m1、__riscv_vmv_x_s_u32m1_u32。
详细用处及建议语义见 REQUEST-INTRINSIC.md；头文件和 Coq 源搜索均没有这些名字。

## 第二阶段与工作量

库齐备后：先原版 QEMU 差分（zig 交叉编译），再工具 lowering、三 VLEN QCP 单元、循环不变量和模和证明，最后组包。开发 jobs=8；最终 jobs=32；QCP 每进程<=64 GiB、coqc<=32 GiB，外层有限 timeout，不用 Coq 战术 timeout。新 runner 用 Python resource/proc 记录资源，不依赖 /usr/bin/time。
完整门禁须满足合同逐字比较及变异负控、差分重跑、调用闭包、Print Assumptions 白名单、完整命令和 partial 状态；复制 pkg 到另一位置完整复跑。预计补库后的证明工作为数小时到一工作日（未实测），任何单命令预计超过两小时交监督者运行。
复用预计能省去基础模和、前缀分解的重复开发；实际节省时间未知，不声称历史 VC 可直接通过。

计划写完无需审批即可继续，但本次已命中“统一库缺 intrinsic”明示停止条件，提交请求后停止。本轮未修改 A/Bopt、未新增公理、未收窄 spec。

## 2026-11-29 v1.7.4 恢复

已完整读取 MSG-LIB174 与共同要求，改用 v1.7.4；原缺项全部存在，旧 REQUEST 保留历史。新 manifest 和 SHA256SUMS-v174 已钉在 pkg/ledger.json。原版 QEMU 差分 7 配置 ×1020 用例通过，正在构建 QCP 证明，不以此测试替代整核证明。

已完整读取 MSG-RESUME-NSV；继续 v1.7.4 与本批既定流程，不因旧额度阈值停止。

## 规格精确化

A/Bopt 对 params 只有非空断言，不解引用；移除旧包沿用的 params 字节所有权与 Tag ghost，使输入域覆盖任意非空 params。通过 QCP frame 保持调用者自有的 params 内存，不为证明额外要求 params 与输入分离。此为证明合同扩域，原 C token 不变；最终门禁须重生成全部单元。

## 2026-11-30 交付完成

固定 VLEN128/256/512 的 C-shim 等价性已完成。gate-cachefixed-final 与 relocated-cachefixed/run 两次最终完整 --jobs32 门禁均 rc=0；各663项 C义务、模块匹配、白名单与18项门禁通过。运行后98文件包与异路径副本仍逐字一致。结果边界、条件、复用与重试见 REPORT.md；旧计划和 v1.7.3 阻塞记录作为历史保留。
