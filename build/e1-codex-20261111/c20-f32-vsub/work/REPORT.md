# c20 f32-vsub 报告（2026-11-29，完整验收与搬移复检均通过）

**交付已完成：原版逐位不等价；C-017b/C-018 条件版的三种 VLEN 整核 C 层部分正确性与等价性已通过两次完整门禁。** 原版差异属于既有 NaN 类问题。QEMU 7.2/11.1.3、VLEN128/256/512 均复现 batch=4、A[0]=0x7fc01234、B[0]=0x3f800000：NEON 输出 0x7fc01234，RVV 输出 0x7fc00000。保留原版为主结果，不修改 A/Bopt，不做 NaN 修复变体。

原 v1.7.3 缺项请求已由 MSG-LIB174 指定的 v1.7.4 解决，三个 VLEN 的 m8 减法合同均存在；详见 intrinsic-audit-v174.json，旧 intrinsic-audit.json 保留历史身份。库和整体规则工具冻结在 pkg，ledger 钉 MANIFEST-v174.json、SHA256SUMS-v174 和逐文件哈希。

条件目标：C-017b/C-018 下 VLEN128/256/512 的整核 C 层部分正确性和等价性。有效输入和减法结果无 NaN，允许 Inf、溢出到 Inf、±0、次正规数；padding 可含 NaN。输入各 n+3 个已定义可读 cell，输出各 n 个 cell，缓冲区两两分离。每侧后置条件给出同一个精确 fp32 列表，比较器仍为历史数值/双方 NaN 观察，不能仅由比较器返回值推广成全域逐位等价。固定 LP64、小端、RNE、NEON FPCR=0、RVV SEW32/LMUL8；不包含终止性或 fflags/FPSR。

L1：XNNPACK benchmark/XNNPACK/src/operators/binary-elementwise-nd.c:45–48 选择 fp32 subtraction 配置，:500–533 setup 传递输入指针，不过滤 NaN 数据；src/f32-vbinary/gen/f32-vsub-scalar-u1.c:26–35 检查 batch/指针后逐元素相减，没有无 NaN 检查。因此不以调用路径推断 NaN 不可达；条件直接采用本批第 6 节的既有 C-017b 裁定（XNNPACK PR #11652）。这不作为新的 XNNPACK bug。

## 复用与新增

大量复用已完成 c19-vadd 的可搬移门禁、NEON 循环/尾部内存证明、比较器、策略可靠性证明和原版/lowering 差分框架。旧 f32-vsub 包只作 spec/证明结构参考，未使用其旧 intrinsic 合同或继承其 B0 结论。新增减法数值桥接和条件、m8 固定 VLMAX 主循环与一次动态尾部的证明/不变量、v1.7.4 差分生成表适配。粗估复用省去 60–75% 的基础设施搭建工作，属于人工估计，不是受控成本实验。

## 开发验证与重试

- models-dev：数值桥接、块/拼接、非空 witness、Coq lane 反例及假设白名单通过；--models-only 按规定返回 3，不能作为整体验收。
- difftest-originals：两版 QEMU 三种 VLEN 原版差分，反例复现，无非 NaN 输出差异。
- gate-dev1：原版与两侧 lowering 逐位一致，NEON 60 条义务与 VC_Correct/假设检查闭合。并行诊断先生成了 rvv128 子目录，runner 随后因该目录非空返回 3；这是开发目录协调问题，非数学失败。最终验收使用新的空目录。
- intrinsic-dev：实际 7 种 NEON、5 种 RVV intrinsic 的 22 份模型检查通过、两个位翻转负控被拒绝，rc=0。保留所有命令和 QEMU 尝试记录。
- RVV/组合单元初版缺 parser 的 XNN_OOB_READS 空宏，前端报未定义 token；补充模板宏后成功，无源码补丁。
- RVV 初版通用 tactic 没闭合 12 条义务（块合并、商余数、尾部）。按局部目标改为显式证明，尾部额外明确 retval 与 vsl_app/n 的等式后闭合。开发脚本重用单条日志路径，部分早期日志被覆盖，完整失败命令/资源统计不全；保留现存开发日志和各轮汇总，不虚构完整成本。
- VLEN128 RVV 46 条义务、比较器/组合 21 条义务已通过独立开发检查。三个 VLEN 后续均在新的完整门禁和搬移复检中通过，详见下文。

## 最终验收

首次 final-run 在启动审查时发现库合同门禁的名字提取漏掉 vsetvlmax，主动中断并修正提取表达式；不是证明或差分反例。中断记录不完整，未产生完整 status.json，不作为成功证据。后续使用新的空目录 final-run-v2，通过后以新的运行记录判定；搬移复检只复制 pkg，在独立空目录重新运行，不复用首次运行的 .vo 或日志。

## 需要监督者、性能和成本

当前没有新库缺项、工具规则、C 修复、公理或输入条件申请。性能未测，生产源码原样；不声称性能收益。命令及资源见各 run/status.json；完整 token/累计成本无法由本接口可靠观测，待监督者 CLI 台账归集，未知不记零。每个 QCP/coqc 上限为 64/32 GiB，有限外层 timeout，无战术级 timeout；开发 8 路，最终 32 路。不会在本轮结束时留下后台任务。

### 首次完整门禁结果

`python3 pkg/proof/check.py --jobs 32 --run-dir final-run-v2`：rc=0、passed=true、partial=false、whole_kernel_verified=true；919.986 秒，347 条顶层命令。NEON 60 + 三种 VLEN 各 46 个 RVV/21 个组合义务，共 261 个，全部通过 VC_Correct 闭合与假设白名单；25 条策略可靠性证明也在门禁内审计。vsetvlmax 的合同在三个 VLEN 下均执行逐字比较。原版/两侧 lowering 差分和 22 份 intrinsic 模型检查均重跑，两个负控被拒绝。

getrusage 子进程最大 RSS 为 2,011,748 KiB；这是最大单个子进程读数，不是瞬时聚合内存。QEMU 差分每组 97,152 个 lane；各 RVV 结果相对于 NEON 有 31,849 个逐位差异，均为双方 NaN，非 NaN 输出差异为零。合法条件域执行见证为 `1 1 0 80000000 80000001 00000001`，即 −0 减最小负次正规数产生最小正次正规数；三种 VLEN 一致。


### 搬移复检与交付复核

只复制 `pkg/` 到 `relocated/pkg/`，执行 `python3 relocated/pkg/proof/check.py --jobs 32 --run-dir relocated-run`：rc=0、passed=true、partial=false、whole_kernel_verified=true，853.925 秒、347 条顶层命令、全部 261 个义务闭合。合同 28 条检查记录包含三个 VLEN 的 vsetvlmax；22 份 intrinsic 模型检查和两个负控重新通过。资源最大子进程 RSS 为 2,012,432 KiB，不是聚合内存。

`python3 delivery-audit.py`：rc=0。原包与搬移包的全部 819 个钉住文件及 ledger 逐字一致；外部工具哈希仍匹配。结构化汇总见 `DELIVERY-STATUS.json`。两端冻结生产源码未修改，未新增公理、输入条件或修复变体；没有新的监督者阻塞。所有本轮计算已结束，不留后台任务。

后续由监督者登记原版 NaN 位差异及 C-017b/C-018 条件结果；性能尚未测量。
