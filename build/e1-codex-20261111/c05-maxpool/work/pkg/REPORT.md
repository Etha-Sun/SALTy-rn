# E1 f32-maxpool：C-017 条件等价与可搬移复验完成

**当前有效结论：原版 A≢Bopt 的 NaN 与大 K 反例保留；在 C-017/C-018/C-031 等已登记前提下，获准 A_fixed ≡ 原版 Bopt 的 C层部分正确性证明，在 VLEN128/256/512 全部完成。完整门禁与只复制 pkg/ 的异地完整复验均实际 rc=0、24项门禁全真、partial=false。**

B 侧 NaN 修复已按 HANDOFF-NAN-C017/FIX-AUDIT 撤回，不在当前包中。A 仅保留批准的 size_t 计数修复和已签字的 QCP007 局部改名。该结论相对于钉住的统一 intrinsic 合同、规则 lowering、标准假设白名单和 ledger 前提，不是机器ISA精化或新增终止性定理。性能未测。曾有一次本轮原版 QEMU7.2 执行返回 -11，原因未定，失败和后续成功全量重放均保留。

已完整读取指定交接、共同要求、前任报告和修复审计。前任完整报告保存在 history/pre-c017/work-REPORT.md；其撤回变体和历史运行只作历史，不作为当前有效等价结果。

## 条件与修改边界

- C-017 只用于活动输入浮点值和 clamp 参数，不要求 padding 或初始输出非 NaN。精确位观察、±0、Inf、subnormal、K=0、逆序上下界及未写 frame 保留。数据非 NaN 是用户裁定的输入限制，不能称为已由 XNNPACK 调用路径保证。
- 固定 XNNPACK `867d5a344790802ee067be62f572c2e2722bf6fb` 的 `benchmark/XNNPACK/src/operators/max-pooling-nhwc.c:252–270` 检查上下界非 NaN 且 lo≤hi，`src/microparams-init.c:590–597` 原样保存。已有摘录和哈希在 `pkg/cex/reachability-sources.json`；证明不额外依赖 lo≤hi。
- A 沿用审计批准的 size_t 饱和余量计数，以及 MSG-02z 用户签字的 QCP007 首组11局部名补丁。补丁逐字与 fuzz=0 重建门禁保留。Bopt 采用冻结原版，没有修复、标量辅助遍历或计算重排。
- C-018、C-031、统一裁定25/26的未写 cell 建模及编译前提保持；保证边界仍是相对于统一合同与 lowering 的 C-level QCP 部分正确性，不是 ISA 精化或新增终止性证明。

## 当前新证据

- `pkg/.runs/c017-native-01`：206例×28配置实际 A_fixed/原 Bopt 差分通过，分量 rc=3。
- `pkg/.runs/c017-lowered-native-01`：同206例×28配置实际工具输出和生成 copy 实体执行通过，与同轮 raw 结果逐字节相同，分量 rc=3。
- `pkg/.runs/c017-model-02`：47模块、337项引理从空目录编译与 STANDARD 白名单通过。复用前任非NaN极值/分组与RVV线性归约数学事实，新增 C017.v 的条件定义及连接；无新增公理。
- `pkg/.runs/c017-caller128-01`：公共调用者6字段通过，仍是相对于两侧合同的组件。
- `pkg/.runs/c017-witness-01`：包含 C-017 的具体纯调用几何/参数/结果见证编译及白名单通过，实际分配仍由 native 门禁独立检查。
- `c017-rvv128-01` 80/82字段通过；初始参数注释漏带C017导致Entail04未闭合，旧校正调用移除后的无用rewrite导致Entail22失败。只改证明注释/脚本，未改C；`c017-rvv22-02` 单项通过。修正后的全量接口由完整门禁重新编译。

历史撤回结果完整保存在 `history/pre-c017/` 和 `history/pre-c017-runs/`；后者为原 `pkg/.runs/` 目录映射，文件字节不改。C017 模型开发01是缺直接导入；02/03是泛化树谓词的参数推断；04是括号语法；05新连接组件通过。所有失败保留，不编译 Abort/Admitted 桩充当证明。复用节省仍仅主观工程估计约30–50%，没有受控成本实验。token总量由外层记录，本线程未知，不填零。

## 完整门禁重试（保留全部记录）

- `c017-complete-01`：rc=1，原件、C017原函数体与lowering/copy差分、计数组件、大K、47模块337引理、尾部混合状态、C031、三档公共调用者和四主函数VC生成均通过；在合同审计处因 v1.6.2 引入同名多份命名合同而停止。旧审计器只允许唯一名字。更新为逐份按顺序精确比较，不丢弃任何备选合同，并对每份做双侧变异；`c017-contracts-02` 已通过11032个变异拒绝。
- `c017-rvv128-02`：新版完整输入条件在初始参数注释中保留，82/82字段、完整 VC_Correct、全部白名单通过。无C修改。
- `c017-complete-02`：rc=1，原版执行门禁的 `B-O2-q7-v512-tatrue` 返回 -11，stdout为空。首轮同源码/用例/配置已通过；未归因，未修改用例或屏蔽配置，失败原样保留。仅记录执行异常，不据此伪造数值反例或证明结论；不做地址/信号专项实验。
- 可搬移准备：统一工具自带 `RVV_PTR_LOWER_REPO` 覆盖入口；runner 显式从钉住的外部 proof 环境定位共享工具安装根，避免依赖 pkg 的祖先目录。工具本身字节未改；bridge/spec/ledger/model-sources 未硬编码本 worker 绝对路径。

## C-017 完整门禁通过

命令：`python3 pkg/proof/check.py --jobs 32 --run-dir pkg/.runs/c017-complete-03`。
UTC 2026-11-12 10:06:34–10:45:36，实际 rc=0，24项门禁全部为真，partial=false、whole_kernel_verified=true。
结论是 C-017/C-018/C-031 等 ledger 显式前提下，获准 A_fixed ≡ **原版 Bopt** 的 C层部分正确性等价，固定 VLEN128/256/512。不是原版 A/B 在 C017 下直接等价；大 K 反例说明 A 计数修复仍必要。NaN 传播/位差异按用户裁定保留为实现差异和原版不等价证据，不再作为修复对象。

本次新运行：A385字段、B三档各82字段全部重新编译并组装完整VC_Correct；三档公共调用者18字段；47模型模块337引理；939个库函数的所有命名合同按顺序逐份比较、11032个变异拒绝；206×28 raw与lowering/copy差分；原版NaN及大K反例重放；NEON10种检查形式和各RVV档6种实际使用intrinsic的新执行/Coq检查；C017非空见证；编译前提及10个新goal的B1扫描（1051 VCs、8836 LHS原子、0个文本重复地址嫌疑；不覆盖array/用户谓词）。全部白名单、外层120秒/32GiB和jobs32保持。

Bopt运行源码完全原样；只有既有A计数修复和已签字QCP007改名。无新增修复补丁、私有intrinsic合同、公理或放宽输出观察；性能未测。`c017-neon385-01` 也已独立从基础编译通过385字段完整接口，`c017-rvv128-02` 为82字段完整组件通过，但整核结论仅引用上述完整新运行。

完整门禁输入ledger原样保存在该run的 ledger-used.json。可搬移复验记录如下。完整token用量仍由外层事件记录，worker未知；所有失败、重试与耗时保留。

## 只复制 pkg/ 的异地完整复验

只将 pkg/ 源文件复制到 `/tmp/vekto-c05-c017-j8utd9r3/pkg`，排除历史run、编译缓存和 __pycache__。607个源文件逐字节核对一致，复验结束后这些文件仍全部与复制清单相符。没有复制 work/impl、工作区其他证明文件或既有 .vo。外部钉住的 proof/native 工具和统一库仍是环境前提。

复验命令：

```sh
cd /tmp/vekto-c05-c017-j8utd9r3/pkg
python3 proof/check.py --jobs 32 --run-dir .runs/relocation-01
```

UTC 2026-11-12 10:46:41–11:21:39，实际 rc=0；passed=true、partial=false、whole_kernel_verified=true，24项门禁全部通过。原版反例、两套206×28差分、计数/大K、模型、所有631主函数字段与18调用者字段、合同与11032变异、intrinsic新执行/Coq检查、C017非空性、编译前提及B1，均在异地空目录重新执行。

- 首个完整成功：[pkg/.runs/c017-complete-03/status.json](pkg/.runs/c017-complete-03/status.json)
- 异地状态原样副本：[pkg/.runs/c017-relocation-evidence/status.json](pkg/.runs/c017-relocation-evidence/status.json)
- 复制及进程证据：[relocation-c017.json](relocation-c017.json)、[relocation-c017-process.json](relocation-c017-process.json)
- 异地完整工件：`/tmp/vekto-c05-c017-j8utd9r3/pkg/.runs/relocation-01/`

复验后只更新本包的报告和验证元数据，证明/C源码/合同/工具未改，异地已运行副本保留原样。交付源码及证据哈希见 C017-DELIVERY-MANIFEST.json。无待签字补丁、库/工具缺项或需监督者代跑的超过2小时命令；不再有必须完成的验证工作。未提交git，未写仓库其他目录。没有新增公理、私有intrinsic合同或为证明方便修改kernel。
