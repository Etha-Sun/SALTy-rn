# MSG-04b / v1.6.1 / v1.19 进度（2026-11-12）

Bopt_fixed语义变体已按授权完成，fuzz=0重放和40配置完整状态差分通过；R52使NEON lowering成功。原版反例已连接参考状态与库模型负结果。34模块及12策略fresh编译通过。整核RVV QCP在三种VLEN信号11；包外隔离兼容候选供审核，当前有监测诊断待完成。具体已证边界、待审条件及复跑见REPORT.md。以下保留原计划供溯源。

# c17 x32-packw-gemm-goi 计划与复用评估

> 2026-11-12 恢复更新：完整读取 MSG-03b-v16.md 与最新 E1-COMMON。下文 v1.5 库阻塞已解除，切换并钉住 v1.6。继续完成了原版 QEMU 反例、L1/L2 判定、Bopt lowering 差分和统一库模型诊断引理。新的实际阻塞为 A tuple 分量触发 v1.18 R31 拒绝；已写 REQUEST-TOOL.md。继续完成了所有不依赖该改写的上述证据，并组装部分交付检查器；未把部分结果记为整核等价。

2026-11-11。工作分支 `vekto`；仅写本 work/，不提交 git，不改其他 worker。完整读取 BRIEF 和 E1-COMMON（含全部追加节）。BRIEF 的后续流程覆盖共同要求中的旧“第一阶段写完就停”，但保留明确停止条件。统一库采用 v1.5，规则工具按 BRIEF 要求采用仓库 v1.18，实际运行前仍须校验版本和 sha256。

## 差异与候选反例

- A：原始 NEON，NR=2；每两通道交错打包，KC 按 2 再按 1 处理。
- Bopt：偏置分支外提，NC 按 4/2/1 处理，KC 使用 e32m2 的动态 VL；tuple segment store 交错两通道。目标为 VLEN128/256/512。
- 奇数 NC 尾块，A 只写每个权重对的第一个槽，第二个保持旧值；Bopt 写第一个槽并将第二个槽清零。
- 奇数 NC、bias=NULL，A 的 vst1_u32 清零两个 bias 槽；Bopt 的 vl=1 store 只清零第一个槽。这是另一个全状态差异。
- 最小候选：g=nc=kc=1，nr=2，kr=sr=1，extra_bytes=0，输出预填非零。bias 非空时，权重填充槽（word 3）预期 A 保留、Bopt 清零；bias 为空时，额外预期 bias 填充槽（word 1）A 清零、Bopt 保留。这里只是静态推导，尚未 QEMU 复现。
- 原 harness 比较 RVV 与 scalar，并非本轮原始 A 与 Bopt，不能直接作为等价性证据；原 harness 自身仍包含旧版本路径引用，不执行它。

## 复用

- 旧包 `build/qcp-kernel-framework/verification/qcp/verified/x32-packw-gemm-goi/`：已读 README、checkpoint、spec。其 PWMap、PWOutput、有序写入 fold、几何/地址引理、LaneLoadBridge 可作模型与证明参考。
- 旧 A 经 helper 抽取和 LD2 拆分；旧 B 为 m4 且 tuple 拆为 vsse。旧证书不覆盖原始 A 或 Bopt，不复制旧 intrinsic 合同，不继承整核结论。
- 复用图确认为 medium，0/8 语义模块直接覆盖，观察关系需要先判定。库缺项清单见 REQUEST-INTRINSIC.md；逐头文件检查与哈希见 intrinsic-audit.json。
- 模板已查看 w22-e3-f32qs8cvt/work/pkg-v3 的结构、ledger 和 check.py：后续复用其 fresh-run、非零 partial 状态、合同逐字比较和变异门禁思路。

## 执行顺序与缺口

1. 先完成本计划。若无共同要求中的停止条件，立即继续，无须阶段确认。
2. 第二阶段 a：用 include 原始冻结文件的 harness 编译真实 NEON/RVV，QEMU 复现上述两个差异，RVV 三种 VLEN。内存范围仅代码分析；不做触发异常的实验。
3. L1：追踪固定 XNNPACK 的 nr2 config、operator setup、GEMM 消费者和 init。已定位 gemm-config.c:1612–1618、1632–1638 将 NR2 packer 与 4x2 GEMM 绑定；尚未完成消费者填充槽读取和真实调用可达性的审计。按 BRIEF 的监督者规则据证据判定 bug 或 [VEKTO-R-候选]，不可擅自忽略填充槽。
4. 第二阶段 b：确定关系/必要修复后，仅使用 v1.18 规则工具生成兼容副本；原版留存。以统一库合同建立两侧完整 VC、比较器与证明依赖闭包。32 jobs、逐进程有限 timeout、内存至多32 GiB。
5. 组装 pkg/，钉住源码/库/工具，落实六项最低门禁，从空目录运行 proof/check.py --jobs 32，报告完整状态。

预计补库及裁定之后尚需数小时至一日；未实测。预计超过两小时的完整运行应留命令交监督者。当前明确阻塞为统一库缺 intrinsic，依共同要求必须停止；不启动第二阶段，不通过自建合同或手改 C 绕过。
