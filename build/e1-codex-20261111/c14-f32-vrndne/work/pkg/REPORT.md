# c14 / f32-vrndne：包可搬移性验收

结论不变：冻结原版 NEON A 与最终优化 RVV Bopt 在既定前提下，对全部 binary32 输入的有效输出数值相等或双方均为 NaN。固定 VLEN=128/256/512。

MSG-06b 的验证仅复制 pkg 到新目录；该目录父级没有 impl，也未复制旧 Coq 编译结果。在副本 pkg 中运行：

```sh
python3 proof/check.py --jobs 32 --run-dir ../run
```

完整结果为 **rc=0、passed=true、partial=false、whole_kernel_verified=true、pending=[]**，耗时 1370.898 秒。验证副本相邻的 run/status.json、run/ 下各阶段日志为原始运行记录；运行位置可以改变，不影响包内资源定位。

## 修复

冻结原件随 `impl/` 交付。总入口和差分程序均核对 ledger 的 frozen_sources_sha256，删除对包外 work/impl 的原件比较。B1 扫描器、NEON 检查生成器及表、RVV 签名清单逐字保存在包内，原哈希和历史来源在 vendored_helpers；来源路径仅作溯源，不用于运行。

已验证的 71 个包内输入文件与交付包完全一致，151 个固定外部依赖哈希通过。运行记录没有引用原 pkg 或原 work/impl；7 次 B1 调用均使用副本 tools/scan_goal.py，intrinsic 阶段使用副本中的生成器和清单。

统一 intrinsic v1.6 和配置好的验证工具链仍由共享环境提供并钉住哈希；没有复制或改写 intrinsic 合同。源 kernel、数值模型、合同和证明未修改。

## 完整门禁

| 部分 | 结果 |
| --- | --- |
| RVV 函数体 | 每个 VLEN 60/60，最终模块各 71 项字段假设审计 |
| NEON 函数体 | 69/69，最终模块 90 项字段假设审计 |
| 比较器及公共调用方 | 每个 VLEN 21/21，最终模块各 36 项字段假设审计 |
| 数值/位操作/列表/内存/全域桥接/witness | 从源码重新编译并查假设，通过 |
| 原版和生成版回归 | 22 配置，每配置 97152 有效输出 lane；实际比较器与 copy 体被执行 |
| 合同门禁 | 6 组合同一致，957 个 token 变异被拒绝，空白变异接受 |
| intrinsic 差分 | 14 个 NEON、10 个 RVV 名称；44 份模型检查、2 个输出变异负控制、44 项假设审计 |

共 312 项函数体义务、7 个最终 VC_Correct 模块，411 项最终模块字段假设审计通过 STANDARD 白名单。不导入生成的 Admitted 桩，不新增公理或战术级 timeout，禁止 addr_of_arrow_field_inv。B1 的扫描范围仍限显式 points-to。

## 前提与证据边界

batch 为正的 4 字节倍数，输入/输出非空；C-018 的输入、输出区域分离；NEON 有效输入后额外三个 float 单元可读、数值未定义。没有有限值、非 NaN 或输入数值范围条件。

NEON FPCR 为 RN、FZ=DN=AH=0，RVV frm=RNE。编译 -O2 -ffp-contract=off -fno-fast-math -static；NEON intrinsic 另检查 O0/O2。观察不含浮点状态标志。

这是统一 intrinsic 合同下的 C 级 QCP 合同/循环不变量证明，加有限硬件/模型差分；不表述为 ISA 层无条件总正确性。全部历史 NaN payload 位差不构成既定观察下的反例。

## 重试与复用

首轮本地搬移验证的全部证明通过，但末尾 NEON/QEMU 7.2 进程非正常退出，总入口保持 rc=1。同一二进制和参数再次运行 rc=0。随后把既有的 signal-11 五次有限重试同时用于 NEON：保留每次尝试，只有完整成功数据进入模型检查；不重试数值差异或 Coq 证明失败。先单独预检差分驱动 rc=0，再进行本次完整重放 rc=0。

复用全部已有证明和按原哈希打包的辅助输入，本次仅修复封装和驱动。整体证明阶段的历史结构性节省粗估 0.5–1 个工作日，非受控成本测量。本轮无新增条件、变体、签字或缺库/缺规则请求，未提交 Git。
