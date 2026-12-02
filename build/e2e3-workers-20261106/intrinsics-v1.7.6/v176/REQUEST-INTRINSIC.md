# v1.7.4 新请求：vld1_u8 的短尾部混合初始化窗口合同

状态：等待统一库维护者处理；遵循 MSG-02，在此合同缺口处停止目标证明。之前的两个 RVV vx u8m8 min/max 缺项已由 v1.7.4 解决，本请求是新的调用形态缺口。

## 函数、调用点与需要的域

- 原 intrinsic：`vld1_u8(const uint8_t*)`。
- 统一库指针入口：`qcpo_vld1_u8(uint8x8_t*, const uint8_t*)`。
- 冻结 A：`pkg/impl/u8-vclamp.A-neon.c:53-54`，当剩余 batch=r、1≤r≤7 时载入8字节；随后只存出r个有效字节。64字节主循环与8字节完整块不需要这个扩展。
- 输入前batch个字节有值，后7字节只要求可读，不要求初始化。XNNPACK `benchmark/XNNPACK/include/xnnpack.h:24-32` 仅承诺额外分配的 `XNN_EXTRA_BYTES`，非Hexagon为16；没有padding赋值要求。项目 `CONDITIONS.zh-CN.md` 末尾对argmaxpool的11-12 C-032说明也明确“不要求其已初始化”。

## v1.7.4 的缺口

`neon/neon_contracts.h:340` 的唯一默认合同要求整个载入窗口来自
`UCharArray::full(base,n,L)`，然后返回 `n_vld1_u8(win_get(idx,8,L))`。
未发现这个函数的 `mixed_full`、前缀定义/尾部未定义、或同等形式的命名合同。

这不能用包内策略弥补：QCP `CommonAssertion.v:450-455` 的 `store_uchar` 要求有值的 `store_byte`，而 `undef_store_uchar` 使用 `store_byte_noninit`；`Assertion.v:79-84` 明确后者还允许 `single_Noninit_mem`。因此可读的undef字节不能无条件变成某个full字节。不能把要求7个padding字节已初始化当成XNNPACK依据支持的输入条件。

## 建议接口（请在统一库实现与审查，不在本包定义）

参考已有 `vld1q_f32` / `vld1q_u32` 的mixed-window设计，给 `qcpo_vld1_u8` 增加命名的mixed合同，保留旧默认合同逐字节不变：

- With 窗口的 `list (option Z)`、base/n/idx；Require合法8字节可读窗口、`UCharArray::mixed_full` 输入资源、独立输出寄存器undef。
- Ensure保留输入资源，输出8字节寄存器；Some位置返回对应byte位模式，None位置取任意合法byte值。只对已定义位置承诺精确结果。
- 调用方用 `[Some(valid input)...; None(padding)...]` 组合full有效前缀与undef padding。尾部只有前r个载入lane参与最终写出。
- 必要Coq关系/长度/已知前缀投影引理，以及与默认full合同一致的特例。若统一库采用其他等价接口，也可由维护者确定。

证据建议：对已定义窗口重跑真实NEON差分；改变具体padding值，检查有效前缀不受影响；混合状态用模型/前缀不干扰引理核对。这里不申请运行读取未初始化数据的实验，不作保护页或触发异常实验。

只需NEON的 `vld1_u8` 短尾部形态；本kernel不要求 `vld1q_u8` 的mixed扩展。Bopt_fixed RVV只访问逻辑batch内的active字节。

## 现有草案处置

现有QCP草案 `gen_units.py` 曾要求 `full(input,batch+7,L)`。它额外要求padding初始化，不能算目标域的整核证明。已标为初始化padding的诊断原型并加显式开关，主入口check.py保持partial、非零返回；不通过缩域交付。源A、冻结Bopt及批准的两行修复均不因本请求修改。
