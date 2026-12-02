# E1 c30 u8-vclamp：最终报告（2026-12-01）

## 结论

冻结原版存在 BOPT-001 参数布局不兼容及表示重放反例，保留为主结果。监督者批准的 Bopt_fixed 仅把两个参数字段由 uint8_t 改成 uint32_t；在下列明确条件和内存合同下，已完成 A（NEON）与修复变体（RVV VLEN=128/256/512）的 QCP 条件等价验证。A 和原 Bopt 均未改动。

完整门禁和仅复制 pkg/ 的搬移完整门禁均返回 **rc=0、passed:true、partial:false**：

| 运行 | 记录 | 用时 |
| --- | --- | --- |
| 工作目录，--jobs 32 | [runs/v176-full-03/status.json](runs/v176-full-03/status.json) | 1251 秒 |
| 仅复制 pkg/ 后，--jobs 32 | [delivery-v176-relocated/full-01/status.json](delivery-v176-relocated/full-01/status.json) | 966 秒 |

主门禁成功后更新了 ledger 的 proof_complete 结果字段，再复制包。两个包的全部 145 个文件（忽略 Python 运行时 __pycache__）逐字节一致；当前 pkg/ledger.json 的哈希与搬移成功记录完全一致。包内没有历史 .vo 或 Coq 战术缓存依赖，生成物和缓存位于各自空目录开始的 run 目录。

## 原版反例、条件与变体

BOPT-001：XNNPACK 参数表示中 min/max 为两个 uint32_t，偏移 0/4；原 Bopt 重复声明为两个 uint8_t，读取偏移 0/1。同一参数表示 min=20、max=200，输入字节 100 时，A 输出 100，原 Bopt 读取为 [20,0] 并输出 0。门禁在 C/QEMU 级重新复现。

表示重放通过 memcpy 把同一参数字节序列复制到每个源文件自己声明的合法对象，不使用不兼容对象指针强转。不声称冻结原 harness 是良类型的整程序复现；原 Bopt 与真实参数声明的集成类型冲突另有历史编译证据。

[VEKTO-V-candidate] 两行修复及监督者批准记录在 [pkg/variants/](pkg/variants/)；门禁对冻结原版应用 patch --fuzz=0，检查结果与修复文件逐字节一致。没有顺手改变优化、计算顺序或其它 C 行。

另一个顺序差异仍保留：A 的短路径 min→max，而 Bopt 为 max→min。反序界限 lo=1、hi=0、长度 1、输入 100 时 A=1、修复变体=0。按既定 C-019 使用有序界限，不修改 A。

共同合同与边界：

- C-018：输入、输出互不重叠。SL 合同还显式包含独立参数资源，完整内存前提见 [pkg/spec/INTENDED-CONTRACT.md](pkg/spec/INTENDED-CONTRACT.md)。
- C-019：lo <= hi。
- [VEKTO-C-candidate] 0 <= lo <= hi <=255：依据 XNNPACK microparams-init.c:738–750、798–809 的初始化路径，文件哈希与位置钉在 ledger。
- batch 个输入字节已定义，L 长度严格等于 batch；随后 7 字节只要求可读，允许未初始化。依据 include/xnnpack.h:24–32；未添加初始化前提。
- RVV 分别固定 VLEN=128/256/512、SEW=8、LMUL=8；对满足统一库 vsl_ok 的选择函数 vf 证明。QCP 配置为 arch=64、endian=little。

形式检查覆盖 QCP 的部分正确性义务，依赖钉住的 lowering 和 intrinsic 合同。循环进展的代码论证是 NEON 两循环分别减 64/8，RVV 由 vsl_ok 保证 0 < vl <= batch，剩余计数严格减小；不另声称已经构造总正确性逻辑中的整程序定理，也不声称编译器、机器码或任意硬件 VLEN 的正确性。

## 验证证据

两次完整运行都从头生成并检查：

- **381 个具名义务**：NEON 147，三个 RVV 各 44，三个 spec/witness 各 34。
- 7 个实际 `VC_Correct` 模块；**406 个字段**的 Print Assumptions 审计。只出现钉住的 STANDARD 白名单条目，未使用 addr_of_arrow_field_inv、Admitted、新公理或战术级 timeout。
- 所用 intrinsic/copy 合同和各侧 callee 合同逐 token 匹配，**46 处合同变异被拒绝**，调用闭包完整。
- B1 扫描覆盖 7 文件、471 个生成目标块、2023 个 points-to 原子，重复地址左侧资源为 0。扫描按文本地址识别，不能单独代替 SL 证明或非空 witness。
- **22 个 C/QEMU 场景，每场景 1872 次调用**：冻结原版、批准变体、lowering、原布局/顺序反例均重跑；有序界限下修复变体匹配 A。
- 执行实际生成的 NEON/RVV copy 体，显式检查生成头的 include、调用和无重定义；执行 [pkg/spec/compare.c](pkg/spec/compare.c) 的原函数体及正负控制。
- NEON 16 个操作共 **5960** 个模型/差分用例及 16 个负控制；RVV 每种 VLEN 的 load/store 各 63、max/min 各 441、copy 9、vsetvl 14，包含 QEMU 7.2、11.1.3 和 tail-all-ones 配置。
- 新 mixed-load 合同 **7600** 个用例、两种 QEMU、已知长度 0..8、偏移 0..16、四种 padding 变体及三个负控制。差分测试的 backing bytes 初始化以取得确定数据；通用合同仍允许额外字节未初始化。
- [pkg/spec.c](pkg/spec.c) 实际调用两侧逐 token 相同的 callee 合同，再执行逐字节比较器；[pkg/spec/witness.c](pkg/spec/witness.c) 从具体局部数组构造长度 1、逻辑输入 [0]、界限 [0,1] 的合法调用。三 VLEN 的 witness 义务及相同逻辑输入/参数的 C/QEMU 调用均通过。

统一库为 **v1.7.6**，MANIFEST-v176.json 与所用文件哈希钉在 [pkg/ledger.json](pkg/ledger.json)。使用库提供的官方 QCP-only alias 选择 qcpo_vld1_u8_mixed；旧 full-load 合同不变。规则工具 **v1.23.10** 整体放入 tools-vendor 并钉哈希；只调用包内副本。每个 QCP 上限 64 GiB、coqc 32 GiB，均有有限外层 timeout。编译前提包括 -O2、-static、-ffp-contract=off，并由门禁检查。

mixed-load 子门禁按统一库接口使用 --stage additive，子进程约定返回 3；包门禁另行重跑全部实际使用的 NEON/RVV API 检查，并要求新增覆盖和负控制完整成功。这不把部分整核证明当作完成结果。

## 复用与新增

复用统一库的 NEON/RVV 数值模型、全部 intrinsic/copy 合同、mixed-load 模型与策略；复用 W13 的 fsep_apply、c14/c29 的数组策略和比较器结构、W22 的 B1 扫描。主要新增 u8 clamp 前缀、RVV active-lane/拼接、NEON 字节/半字/字存储与 vext 引理、mixed-load 有效字节连接、逐义务脚本及可搬移门禁。粗估这些现成模型和门禁结构节约约一半的从零开发工作。

## 中间失败和重试

历史 initialized-padding 原型不计入当前域证据；MSG-02 停止记录保存在 history/msg02/。本轮关键记录：

- 新模型后复用了旧 .vo 的一次开发运行被 Coq 一致性检查拒绝；随后在新目录重新编译目标，不计为证明成功。
- 两个旧数组对齐脚本会全局展开整数常量，已停止并保留 interruption.json；改为证明整个数组断言相等再替换。
- full-01 在两项通用 csimpl 尚未返回时停止并标记 partial/rc=130。复用已有显式 eval_addr 改写后，两项完成证明和审计。
- 开发 goals 门禁的 flat 路径错误已修正；该次 rc=1 保留。
- full-02 的所有证明、审计与测试组件通过，但末尾因 Coq 战术缓存写入 pkg 而身份检查失败，rc=1。缓存存入 history/v176-cache-contamination/；改为所有子命令在新 run 目录执行，再完整复检。没有放松身份检查。
- 主成功运行：intrinsics-rvv-1 的 VLEN128/QEMU 7.2 返回 -11；按 MSG-c30-03 保留记录，在 intrinsics-rvv-2 单次重跑成功。
- 搬移成功运行：intrinsics-neon-1 的 vld1q_u8/QEMU 7.2 返回 -11；保留记录，在 intrinsics-neon-2 单次重跑成功。没有连续两次失败，也没有为重试改变 C、合同或输入域。

## 需要监督者处理

没有新的合同、工具规则、条件或人工兼容改写裁定请求。BOPT-001 保持监督者批准的两行最小变体，按既有 V-candidate 流程供用户统一审阅。未提交 Git，未修改其它 worker 的文件。
