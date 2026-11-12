# E1 c02 f32-dwconv-minmax — 原版不等价证明包

结果为原始 NEON A ≠ 原始优化 RVV Bopt。两份原件字节不变，不实施求和次序或布局修复。有限反例：channels=4、width=1、bias=2^24，三项乘积为 0、−2^24、1；NEON 输出 0，RVV VLEN128/256/512 均输出 1。

证明链包含四份整核 C-to-own-model `VC_Correct`（571 项义务）、三份同一调用体的具名结果合同（18 项义务）、具体 176 字节有效堆 witness，以及对公开 Ensure 的形式化反驳。每次完整门禁从源码重编这些证明；历史记录或仅含 Qed 的文件不作为成功凭据。

`spec.c` 按 W27 的反驳格式给出待检验的观察合同。返回常量 1 的调用体依次运行两个原件；Ensure 同时保留已证的具名模型关系和待检验的数值相等/双方 NaN 观察关系。`proof/pair/` 对相同 C 调用体证明具名结果合同；Coq 从实际 QCP 目标提取完整入口前提及公开后置条件，证明存在入口堆而该公开后置条件不可满足。门禁成功表示不等价证明完成，不表示公开等价 Ensure 成立。

[VEKTO-C-018] Require 中采用只读数据、指针表与输出的分离所有权，不覆盖原地调用。只读窗口可以复用映射中的同一单元；单侧输出窗口之间不另加不重叠条件。观察保留 IEEE 数值相等（包括正负零）或双方 NaN，不排除非有限输入。

可信基础及表示边界：统一 intrinsic 库固定 v1.1（SHA256SUMS：`a2b11fb7a5e322e1cc4ed96bf11a92b9ab4f46f5ebc30350521458f12e0bc71a`），使用库约定的 RNE/FPCR 环境。RVV 固定 VLEN128/256/512、e32m4，覆盖各 profile 所有满足 vsl_ok 的 VL 函数。QCP 的 C/字节内存模型及 v1.15 规则改写为前端基础；函数合同为该体系的偏正确性合同。具体 witness 沿用 W29 的显式字段表示前提：min(p)=p、max(p)=p+4；门禁用两种实际交叉编译器目标检查 8 字节指针、4 字节 float、0/4 字段偏移。这些表示等式是 witness 的可见参数，不是新增公理，也没有加入原函数 Require。原件有限反例另在真实 C/QEMU 执行中终止并重现。

在已配置的服务器研究环境、本目录中运行：

```sh
python3 proof/check.py --jobs 32 --run-dir /absolute/path/to/an-empty-directory
```

rc=0、partial=false、passed=true 才签发完整不等价结果；未闭合义务保留 rc=3，其他门禁失败返回非零。status.json 及其引用的子记录保存完整 argv、退出码、公理审计和日志。Coq 批次配置 32 workers、有限超时和每进程至多 32 GiB；主数学/VC 批次为 16 GiB。

门禁重放原件 C/QEMU 与封存的 `cex/expected.json`，重跑规则改写/内存策略，检查完整签名和合同及变异控制、C token、完整调用域交集、调用闭包、实际字段 ABI，重编全部数学/堆引理、四份实际整核和三份调用者，检查 STANDARD 公理。包内不定义替代 intrinsic 合同。`proof/diagnostics/` 为历史诊断，不属于受信编译入口。
