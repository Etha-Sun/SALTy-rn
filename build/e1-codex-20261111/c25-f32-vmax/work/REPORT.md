# c25 f32-vmax（新服务器重建）

当前主结果：冻结原版 A ≢ Bopt，NaN 类 DIV-001。C-017 条件版已在 `final-run02` 完整门禁通过（rc=0，261 项实现/比较器/调用者义务）；去除可变 Coq 缓存并调整子进程 cwd 后，复制 pkg 的完整搬移门禁也已通过（`relocated-run01/status.json`，rc=0）。未改 A/Bopt、未做修复变体、未提交 git。

## 原版差异与 L1

新执行 `dev-originals/status.json`：NEON 60 案，RVV VLEN128/256/512 各 60 案。最小反例为 n=1、A[0]=0x7fc12345、B[0]=0x3f800000。NEON 返回 0x7fc12345，RVV 返回 0x3f800000。其余长度覆盖 4、15/16/17、31/32/33、63/64/65、127/128/129、257；左右单侧 NaN 均成立。缓冲区分离、padding 满足可读范围前提。原版两侧均从 pkg/impl 冻结副本编译，由 QEMU 执行；不计作物理硬件或形式证明。

L1 代码分析：固定 XNNPACK 的 `src/operators/binary-elementwise-nd.c:82–85` 将 fp32 maximum 分派到 f32-vmax；`:500–525` 的 setup 直接保存输入指针，没有排除 NaN。`src/configs/binary-elementwise-config.c:726` 开始的初始化选择 ISA 实现。该版本选择 neon_u8，不声称恰好调用本案 u4；本案 u4 的显式 assert 同样不排除 NaN。因此没有将反例判为真实调用不可达，也没有将 C-017 描述成 XNNPACK 强制条件。按本批明确裁定和既有 CONDITIONS 的 C-017/P-NaN，仅报告无 NaN 输入上的缩小结论，保留原版反例为主结果。未访问 kernels/target。

## 条件、模型边界

- C-017：两个活动输入列表无 NaN，允许 Inf、正负零、非规格数；max 不额外产生 NaN。
- C-018：输入与输出资源分离。本包沿用旧 f32-vmax 规格中两个输入资源也分离的内存形状；不覆盖两个输入彼此别名的调用。
- batch 正数、4 的倍数；n=batch/4。两输入各有 n 个定义的 float，后随 3 个可读而可未定义的 float；输出各有 n 个可写 float。padding lane 的取值由共享 mixed-load 合同任意量化，未通过初始化 padding 来缩小域。
- LP64、little endian、binary32，FPCR FZ=DN=AH=0、RVV frm=RNE。原版差分均关闭 fast-math 和 FP contraction。VLEN128/256/512、SEW32、LMUL8；vsetvl 函数全称量化，满足共享库 legal-VL 关系，不限定为 QEMU 的某种实现。
- 公开比较器观察为数值相等或双方 NaN；无 NaN 数值桥实际证明输出列表精确相等，保留零符号。
- 保证边界为共享 intrinsic 合同下的模块化 C/QCP 部分正确性。不是 ISA/编译器端到端精化或完整终止性证明；不观察 FP flags/traps。

## 复用与新增

共享 intrinsics-v1.7.3 的合同、类型、Coq 模型、mixed-load 策略直接引用，ledger 钉住 MANIFEST-v173.json 及实际依赖哈希，未在包里重定义 intrinsic 合同。规则工具完整 vendor 到 tools-vendor；只调用包内副本。

从 c01 复用 FloatBridge/FloatOrder/CompareBridge 和 ClampBridge 的非 NaN min/max 证明（抽成 LaneBridge）；从 c14 复用内存桥、比较器、策略与若干比较器证明；从旧 final-minmax-reproduction 复用原版 QEMU harness；旧 f32-vmax 修复 RVV 及旧 intrinsic 合同未进入本包。

新增：双输入 max 的列表语义及跨 ISA 桥、NEON 混合载入有效 lane/尾部切片桥、双输入循环/返回证明、公共规格与调用者证明、原版/生成代码精确位回归、可搬移门禁与身份账本。数学基础、内存和比较器大部复用，粗估省去过半基础证明编写；未做对照实验，不把该估计当成本测量。token 总量 NR，不能从文件行数反推。

## 开发运行和重试

开发按 --jobs 8（单侧池）运行；coqc 外层 300/600/900 秒与 32 GiB，QCP 64 GiB。未用战术级 timeout、未引入新公理、未调用 /usr/bin/time。

- 规则工具：A 21 处 lowering；Bopt 8 处，均无拒绝。
- 原版 NaN 差分已通过预期结果断言。
- `dev-regression-assertions`：每配置 8320 次原版/生成体调用、542880 个活动 lane/体（以实际日志为准），精确位匹配 bit-key oracle，输入和输出剩余区域检查通过。最终门禁另加入公共比较器原函数体及负控制。
- RVV128 首轮通用战术 22/46；补齐实例参数、资源初始化、索引算术及循环/返回引理后，45/46 加最后 1/1，覆盖全部 46 项。
- NEON 首轮 49/60；补齐 mixed 输入、尾部分支、bit 条件与输出拼接后，各剩余项分别通过。主循环算术多次失败后改为查看剩余目标并分别解决空间与纯算术目标，避免把纯命题误用为分离逻辑目标。
- 公共比较器/调用者首轮 18/21；补齐两个输出列表长度和输入长度的空间事实后，其余 3/3 通过。
- 辅助数学引理实例推断失败后，改成显式传递输入列表及 load 关系。未通过改 C 解决。
- 早期开发脚本的根目录单 VC 日志会被后续轮次覆盖；各轮 status、命令和源仍保留，上述重试摘要记录了诊断。完整门禁使用独立空目录，不覆盖历史结果。
- 首轮完整门禁 `final-run01` 返回 3：NEON 60/60，但闭包文件漏写 Require，报“VC000 is not a module or module type”。修复后按开发闭包脚本实际编译通过。
- 首轮回归发现 Zig -O3 自动定义 NDEBUG，旧 harness 中的 C assert 被关闭；该部分回归撤销为证据。原版 NaN 输出仍由 Python 逐条断言验证，不受此影响。现显式 -UNDEBUG，加编译期 NDEBUG 拒绝，并修正 ±0 的负控制，`dev-regression-assertions` 重新执行全部 C 断言后通过。后续完整门禁同时检查该编译前提。

## 需要监督者

无阻塞事项；不需要新 intrinsic、源码修复、人工兼容改写或新增条件裁定。

## 性能

本轮未测性能；QEMU/Coq 墙钟只作复现与验证成本记录，不作为 kernel 性能数据。原始 A/Bopt 未修改，没有新修复变体的性能结论。

## 完整门禁与搬移记录

`final-run02/status.json`：--jobs 32，rc=0、passed=true、partial=false、whole_kernel_verified=true，约 387.7 秒。NEON 60 项、RVV 三种 VLEN 各 46 项、公共比较器/调用者三种 VLEN 各 21 项，共 261 项；全部落实 VC_Correct 接口并通过假设白名单。原版反例、启用 C 断言的回归、合同逐字相等与变异检查、B1 扫描均在门禁中重跑。

搬移预检发现 Coq 在 pkg cwd 写入 .lia.cache/.nia.cache；它们是可变缓存，已从交付包和 ledger 中移除。当前 runner 的子进程 cwd 改为 run 目录（与 final-run02 的 runner 唯一代码差异），证明源码、规格、kernel、intrinsic、工具副本均未改变。先前 ledger 保存在 `ledger-before-readme.json`，便于核对。

只把 pkg 复制到 `/tmp/c25-vmax-relocate-20261129-run01/pkg`，未复制 work/impl、开发目录或 .vo；对复制后的 pkg 从空的 `relocated-run01` 执行 --jobs 32。该记录是最终交付 runner 的权威复跑证据。

实际工具版本见 `tool-versions.json`：Coq 8.20.1、Zig 0.15.2、AArch64/RISC-V QEMU 均为 7.2.0；工具实际二进制哈希已由 ledger 钉住。

最终搬移门禁：rc=0、passed=true、partial=false、whole_kernel_verified=true，374.4 秒，--jobs 32。七个接口闭包、261 项实现/比较器/调用者义务及公共模型/策略假设审计全部通过。原版 NaN 反例与启用断言的回归均已从复制后的包重新执行。交付原包与复制包的全部钉住文件、ledger 逐字一致；两包均无可变 Coq 缓存。证据身份汇总见 `DELIVERY.json`。

复检命令（从当前 work 目录执行，运行目录必须为空）：

```sh
python3 pkg/proof/check.py --jobs 32 --run-dir fresh-supervisor-run
```

主结果始终为原版不等价；C-017 是经用户批准的缩小结论。两输入互相分离的继承规格限制、三个固定 VLEN、模块化部分正确性及未测性能的边界见上文。
