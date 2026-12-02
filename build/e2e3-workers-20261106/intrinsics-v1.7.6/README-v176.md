# intrinsics v1.7.6

基于监督者发布的 v1.7.5，只追加 `qcpo_vld1_u8_mixed(uint8x8_t*, const uint8_t*)`；原 `qcpo_vld1_u8` 的全初始化合同、具名模型及所有旧合同逐字节保留，不改 kernel。

新入口要求 base/n/idx 所描述的完整 8 字节可读窗口，输入为 `UCharArray::mixed_full(base,n,S)`，输出为独立 `undef_full`。返回 8 个合法 byte：`Some v` 对应精确 `w8(v)`，`None` 只受 0..255 范围约束；输入 mixed 资源原样返回。`neon/NeonMixedU8.v` 给出长度、范围、已知 lane/前缀投影、padding 不干扰、非空性，以及全初始化时与原 full 合同双向一致的引理。

语义边界：沿用库中 `vld1q_f32` / `vld1q_u32` 已采用的 R47 类外部 intrinsic 读入抽象。它不是从 `undef_store_uchar` 推出某个有值的 `store_uchar`，也不是任意 C 未初始化读取的普遍正确性定理。`None` 的输入内存始终保持 None/undef；调用方不得从未知 lane 推断 padding 值。这里没有新 Coq 公理，也不加强为“padding 已初始化”。需要整个 8-byte 窗口可读，不能只提供 r-byte 有效前缀。

`UCharArray` 的 full/mixed、前缀 full+undef/mixed 转换策略在 `neon/strategies/u8_mixed.*`，其可靠性证明经 StrategyCheck 生成目标、Coq 编译、Print Assumptions 白名单检查。策略不把 undef padding 变成 full。单态 ghost 构造器 `u8_some_all` / `u8_some_pre` 与既有 some_all/some_pre 定义相同，便于 where 子句绑定。

调用方式：

```c
#include "neon_contracts.h"
/*@ include strategies "u8_mixed.strategies" */
#include "vld1_u8_mixed_alias.h"
```

QCP 用 `-slp <neon/strategies> u8_mixed` 映射策略目录，源单元需先 `cpp -P -CC` 展开别名。新名也可直接调用。仅 QCP 单元选择这个新入口；native harness 和冻结源码继续调用真实 `vld1_u8`。完整可运行 caller 模板见 `v176/callers.c.in`，涵盖原 full 调用、新 mixed 调用、full 到 mixed 特例，以及前缀 full+undef 的调用与资源归还。

完整门禁：

```sh
python3 check.py --jobs 32 --run-dir <empty-directory>
```

门禁在空目录现场重跑 v1.7.5 原门禁（内含 v1.7.4 全套、RVV VLEN128/256/512 和两版 QEMU），然后检查本版新增项。新 NEON intrinsic 固定 64-bit/8-byte，不随 RVV VLEN 改变；新增 caller 在三个集成 profile 下解析、生成 goal 并编译。

新增差分：7,600 个实际已初始化的 24-byte 缓冲区，17 个偏移、已知前缀长度 r=0..8、四种具体 padding 完成值，以及每个 lane 的全部 256 个 byte 模式；QEMU AArch64 7.2 和 11.1.3 各跑一次。所有 60,800 个输出 lane 按完整具体内存逐比特核对旧 full-load 模型，同时检查投影后的 mixed 关系；1,836 个分组核对改变 padding 不影响有效前缀。混合初始化状态是模型 ghost 描述，运行时不制造未初始化数据。

负对照分别检查完整具体结果的位翻转、只检查 mixed 关系时已知前缀的位翻转，以及 None 输出超出 byte 范围；都必须因 Coq 模型比较不成立而被拒绝，解析错误或超时不算负对照成功。资源范围只做代码分析，不做保护页或触发异常实验。

依据：[Arm ACLE 的 vld1_u8](https://arm-software.github.io/acle/neon_intrinsics/advsimd.html) 对应 `LD1 {Vt.8B},[Xn]`；固定 XNNPACK 的 include/xnnpack.h 对额外分配与只读 padding 的约定见本版请求快照 `v176/REQUEST-INTRINSIC.md`。这些依据没有要求 padding 赋值。

身份见 MANIFEST-v176.json / SHA256SUMS-v176。每次结果见 status.json、coverage-v176.json、baseline-v175-comparison.json 与 v175-run/ 的本次现场结果；包内 evidence-v176/ 仅存交付摘要，门禁不读取它。`--stage additive` 为部分检查，固定 rc=3，不能作为完整交付。证据范围是 intrinsic 模型、策略可靠性、调用见证与真实指令差分，不是整核等价性证明。
