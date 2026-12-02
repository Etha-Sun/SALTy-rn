# c14 / f32-vrndne：MSG-06b 搬移复检完成

**已修复包外资源依赖，结论不变。仅复制 pkg 到独立目录后，完整门禁 rc=0，passed=true、partial=false、whole_kernel_verified=true、pending=[]。** 本次耗时 1370.898 秒，jobs=32，13 个总门禁全部通过。

## 修复内容

- 冻结 A/Bopt 原件位于 `pkg/impl/`。在 ledger 新增明确的 `frozen_sources_sha256`；总门禁和原版差分入口均核对包内文件与这些冻结哈希。删除与包外 `work/impl` 的比较。
- 将 B1 扫描器、NEON 数据检查生成器及表、RVV 签名清单逐字复制到包内。来源和原哈希记录在 `vendored_helpers`，运行不再依赖相应 worker 工作目录。
- 包自身的源码、证明、策略、生成器、清单均从当前脚本推导的 PKG 定位。外部仅保留 ledger 钉住的统一 intrinsic 库、STANDARD 白名单和已配置工具链；本包不声称附带整个 Coq/QCP/编译器环境。
- 共享库和原版 kernel C、合同、数值模型、证明均未修改，没有新增公理、条件或修复变体。

冻结原件 SHA256：

| 文件 | 冻结 SHA256 |
| --- | --- |
| impl/f32-vrndne.A-neon.c | b02a27bfc9953ba14c6a43c583a566ebf6c41966beebdaa7143042fd4cf319fe |
| impl/f32-vrndne.Bopt-rvv.c | 124dc831d5e28021748c5283ab705d8a654c826159d46a1d4ab6c37392db495c |

## 独立副本验收

仅将 `pkg/` 复制到 `relocations/msg06b-02/pkg/`，未复制 work/impl、旧运行结果或已编译 Coq 文件；副本父目录没有 impl。

实际工作目录：`relocations/msg06b-02/pkg/`。从那里运行：

```sh
python3 proof/check.py --jobs 32 --run-dir ../run
```

本工作区的证据：

- `relocations/msg06b-02/run/status.json`：完整门禁 rc=0 和全部命令、预算、结果。
- `relocations/msg06b-02/complete.log`：完整入口日志。
- `relocations/msg06b-02/relocation-audit.json`：71 个包内输入文件与交付包哈希相同，151 个外部依赖哈希一致；运行记录没有原 pkg 或原 work/impl 路径；7 次 B1 调用使用副本包内扫描器；intrinsic 检查确实使用副本内生成器和清单。
- `relocations/msg06b-02/copy-manifest.json`：pkg-only 复制和冻结原件记录。

| 门禁 | 最终结果 |
| --- | --- |
| RVV 函数体 | VLEN128/256/512 各 60/60；最终模块各 71 项字段假设审计通过 |
| NEON 函数体 | 69/69；最终模块 90 项字段假设审计通过 |
| 比较器及公共调用方 | 每个 VLEN 21/21；最终模块各 36 项字段假设审计通过 |
| 数值、位操作、列表、内存、全域桥接及 witness | 从源码重新编译并查假设，通过 |
| 原版/生成版差分 | 22 配置，每配置 97,152 输出 lane；执行实际比较器/copy 体及非空 witness |
| 合同一致性及变异 | 6 组合同相等；957 个 token 变异被拒绝，空白变异被接受 |
| intrinsic 差分 | 14 个 NEON、10 个 RVV 名称；44 份模型检查、2 项输出变异负控制和 44 项假设审计通过 |

合计 312 项实际函数体义务，7 个完整 `Module Checked : VC_Correct`，最终模块 411 项字段假设审计通过。入口不导入生成的 Admitted 桩，不使用战术级 timeout 或新增公理，未放宽 STANDARD 白名单，禁止 addr_of_arrow_field_inv。

B1 仍只扫描显式 points-to：每侧 RVV 75 个展开义务/269 个左侧原子，NEON 79/193，每侧 spec 35/93；重复地址均为 0。未将其扩大表述为对数组/用户谓词内部的全面扫描。

## 结论与前提保持不变

冻结原版 A（NEON）与最终优化原版 Bopt（RVV）在有效输出逐元素**数值相等或双方均为 NaN**的观察下等价。覆盖全部 binary32 输入，包括正负零、次正规数、无穷和全部 NaN 编码；固定硬件 VLEN=128/256/512，不声称任意硬件 VLEN，不观察浮点状态标志。

前提沿用原版断言的正 batch、4 字节倍数和非空输入/输出；`[VEKTO-C-018]` 输入与输出及两份输出区域分离；NEON 有效输入之后额外 3 个可读、数值未定义的 float 单元。未将回归中的 padding 初始化变成输入条件，没有额外可读范围实验。

NEON FPCR 为 RN、FZ=DN=AH=0，RVV frm=RNE；执行程序核对模式。编译使用 `-O2 -ffp-contract=off -fno-fast-math -static`，NEON intrinsic 检查另覆盖 O0/O2。共享库固定 v1.6，清单 SHA256 为 c7b58c173bf6c367f28de348731e5244a2b9bb4300f4c2efdf711357698c843f；规则工具固定 v1.19.0，全部身份见 ledger。

这是统一 intrinsic 合同下的 C 级 QCP 合同/循环不变量证明。源码到模型采用批准规则工具，硬件/模型对应还包含有限差分证据，不表述为 ISA 层无条件总正确性。RVV 热循环 n 减少 VLEN/4，NEON batch 减少 16，比较器 i 增至 n；终止与模型边界保持原报告范围。

旧回归里每个 RVV 配置相对 A 的 2717 处位差均为双方 NaN，不构成既定观察下的反例。没有新增不等价结论或输入域收窄。

## 复用与重试记录

本次直接复用已闭合的全部证明，仅修复封装与差分驱动。四个辅助输入均按原哈希逐字复制；未修改或在包内重定义 intrinsic 合同。整体证明阶段复用统一库、W22 策略/门禁结构、W01 读取恢复策略和 B1 扫描器，历史结构性节省粗估 0.5–1 个工作日，非受控成本实验；本次未重写数值证明。token/费用由监督者事件流汇总，不记为零。

监督者的首轮 pkg-only 复检指出差分脚本读取包外 work/impl：上次只验证原工作区，遗漏了可搬移性验收，现已修复。

本地首轮搬移运行 `relocations/msg06b/run/` 用时 867.823 秒，312 项证明均通过，末尾一个 NEON/QEMU 7.2 进程非正常退出，总入口保持 rc=1。同一二进制和同一参数再次执行 rc=0、2565 行，记录 `evidence/msg06b-neon-repeat/`。

将已有的 signal-11 五次有限重试同时用于 NEON；保留每次尝试，规范观察文件只接收完整成功尝试的结果，不重试数值不一致或 Coq 证明失败。修正后先在第二副本预检 intrinsic 阶段，rc=0（444.477 秒），再从空目录执行本次完整门禁 rc=0。

原数学证明报告和重试记录保存在 `evidence/REPORT-before-MSG06b.md`、历史 runs/logs；旧 replay 元数据保存在 `evidence/ledger-replay-history-before-MSG06b.json`，未覆盖历史结果。

## 需要监督者处理

无新增裁定、用户签字、缺库/缺规则或超过两小时单次命令请求。未提交 Git，未修改其他 worker 或共享库。
