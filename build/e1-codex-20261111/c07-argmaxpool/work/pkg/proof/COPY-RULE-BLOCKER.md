> 已解决（MSG-02q）：copy 按统一库无函数体合同使用；不需要新规则。门禁核对 native include、实际宏调用、未重定义，并现场差分。以下只保留历史诊断，不是当前阻塞。

# c07：生成的普通向量拷贝函数体缺规则（MSG-02o 后）

v1.5 已解决此前 mixed input 的合同覆盖问题；本请求不再要求改 intrinsic 语义或输入域。当前阻塞在生成的普通 copy 的 C 函数体闭包，不能只把共享头中的 bodyless 声明当作已证函数体。

## 实际调用与最小复现

A_fixed 经包内钉住的 rvv_ptr_lower v1.16 / NEON X-C 后，实际调用 qcp_copy_float32x4_t 和 qcp_copy_uint32x4_t。工具生成的 native 头原文为：

```c
#define qcp_copy_float32x4_t(d, s) (QCP_XC_DISTINCT("qcp_copy_float32x4_t", (d), (s)), *(d) = *(s))
#define qcp_copy_uint32x4_t(d, s) (QCP_XC_DISTINCT("qcp_copy_uint32x4_t", (d), (s)), *(d) = *(s))
```

未开启地址互异诊断时，前一项是 ((void)0)，仍是逗号表达式。库 DESIGN-w31-intr-neon.md §3.4 明确这些是 C 结构体赋值，“不是指令”，有 C 函数体。此前16配置差分已经执行该生成体，但这不能代替函数体证明。

包内 proof/qcp-regression/copy/copy_body.c include **本次重新生成的完整 native 头**，并仅调用该宏。解析用的 arm_neon.h 是空壳：类型已经从未经修改的统一库 neon_types.h 提供；没有私有 intrinsic 实现或合同。ordinary probe 的规格与统一库该拷贝的堆关系相同，但它不是主函数合同，也没有作为已证辅助使用。

1. gcc -E -P -CC 后，QCP rc=1：`Syntax error: unexpected token ','; expected ')'`。
2. 包内批准 v1.16 X-C 规则 rc=1 / R31：`vector-typed expression of kind BinaryOperator is not supported`。
3. 隔离逗号之外的实际拷贝操作，在 plain_copy.c 中测试 `*dst = *src;`：QCP rc=1，`record assignment: no target storage found`。该文件只是小复现，未拿来替换宏或 kernel。
4. 当前仓库 v1.18 也对宏体与直接赋值分别 R31 拒绝（BinaryOperator / UnaryOperator）；证据在 runs/phase-o-copy-01/lowered-v118 和 plain-v118，不是单纯旧pin问题。正式包仍只消费钉住的 v1.16，未私改工具。

两份原 kernel、A_fixed/Bopt_fixed 都没有因这个复现发生改动。最终门禁会现场重做以上 v1.16/QCP 复现，记录完整命令和失败日志，partial=true、rc=1。

## 已查的复用与推荐

W04 已批准模板 `w04-e3-s8rmax/work/pkg-v3/proof/units/rvv/128/shim_copy.c` 使用逐lane循环，属于另一种函数体，不能把其证明直接当作此处 `*dst=*src` 的证明。QCP 的字节/字段资源模型和 W04 的循环不变式可以在改写被批准后复用。

**推荐：规则工具为生成的 copy 辅助增加受守卫的字段/元素拷贝展开，或由统一库提供经过审核的 copy 函数体与证明。** 对这里的一数组字段寄存器，guard 应核对类型、元素宽度/数量、源目标指针、非volatile访问和副作用；展开保留全部lane的位模式，不应循环调用同一个 qcp_copy 以形成证明闭包环。目的地若允许未定义，则使用“已写前缀 full + 未写后缀 undef”的循环不变式；已有值的覆盖由 full→undef 引理支持。真实生成体继续作为差分对照，候选标量函数体也应实际执行并证明。

如果采用手工提供逐lane body 的方案，请明确其与当前生成的 native 体之间所需的审核/等价连接。本轮未自行把生成的聚合赋值换成循环，也未把 ordinary copy 改列为 intrinsic。

停止依据：E1-COMMON 的“源码改写只能用规则工具……不许手改 C”，以及“遇到需要裁定的问题（……工具缺规则……）……停下”。这不是工作量或两小时限额导致的停止；也不是 v1.5 mixed_full 又缺功能。
