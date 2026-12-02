> 当前裁定：监督者已批准 BOPT-001 的两行最小修复（两个字段改 uint32_t），不采用下述历史提案的 include 写法。详见 ../SUPERVISOR-FIX-DECISION.md；批准原文已复制到 pkg/variants/。本轮仅应用该两行补丁。

# BOPT-001：u8-vclamp 参数布局最小修复提案

状态：待监督者批准；未创建、应用或证明任何修复变体。标记 `[VEKTO-V-candidate]`。

## 原版与依据

冻结 Bopt：80feb4564，Git blob `672c01bb27b63a3ad206449b168f67bdd983bf5b`，`impl/u8-vclamp.Bopt-rvv.c:7-12` 自行声明两个 uint8_t 字段，sizeof=2，max offset=1。

XNNPACK 固定提交 867d5a344790802ee067be62f572c2e2722bf6fb：

- `benchmark/XNNPACK/src/xnnpack/microparams.h:142-147`：两个 uint32_t 字段，sizeof=8，max offset=4。
- `src/microparams-init.c:798-809`：xnn_init_u8_minmax_scalar_params 检查 min<max，然后将两个 uint8_t 界限扩成 uint32_t 存入字段。
- 当前 unary clamp 实际配置路径是 `src/configs/unary-elementwise-config.c:3257-3280`（NEON/RVV），指向 xnn_init_qu8_clamp_scalar_params；该 init 在 `src/microparams-init.c:738-750` 量化上下界并写相同的 u8_minmax 字段。不能把 maxpool 的旧 initializer 当作此配置的唯一调用依据。
- `src/u8-vclamp/u8-vclamp-scalar-u4.c:27-28,37-45`：从 uint32_t 字段读界限，先 max 后 min。
- 冻结 SALTy harness `impl/u8-vclamp.harness.c:9,34-36,42-43`：使用 XNNPACK 头文件、20/200 界限，把同一个 params 交给标量参考和 RVV。

## 反例及边界

小端参数字节为 `14 00 00 00 c8 00 00 00`。Bopt 读到 min=20,max=0，max→min 最终输出0。输入100、batch64、C-018及C-019均成立，A与标量参考输出100。

`evidence/run-03/` 已实际跑冻结 A、Bopt（无 lowering、无 intrinsic 替换），VLEN128/256/512，各16种长度（1至1025，含128/256/512前后和流水循环）。每个长度全部输入100；XNNPACK字节表示模式下，Bopt每个元素均为0；A与原始标量函数体逐元素一致且均为100。显式逻辑重打包对照时两端均输出100。这是接口布局差异，不是向量 clamp 算法在同一逻辑界限下已发现不等价。

原始 harness 的同一翻译单元不能直接编译：真实头文件与Bopt重复定义结构体，`evidence/integration-status.json`、`integration.stderr` 已记录预期拒绝。因此运行时证据明确采用表示重放：将标准8字节表示的前sizeof(params)字节 memcpy 到各自真实类型对象，再调用冻结函数。没有不兼容指针强转、没有跨翻译单元不兼容声明；不能把该重放说成原始Zephyr harness已成功运行。

L1：20/200就是冻结harness使用的合法界限，且满足真实init约束；QUINT8等量化参数（scale=1,zero_point=0，clamp=20..200）也生成相同值。增加lo≤hi不能排除本例。把Bopt参数另行打包虽能在对照测试中运行正确，却改变调用接口，不能暗中作为原版等价性前提。

## 唯一建议改动

将Bopt第7-12行的整个重复结构体定义替换为：

```c
#include "src/xnnpack/microparams.h"
```

**一个逻辑改动点，删除6行C，增加1行C（diff共7行）。** 这样同时使用规范字段宽度与偏移，并通过规范头的include guard消除与调用者重复定义。A不变，Bopt向量指令、预加载流水循环、restrict、标量界限转uint8、LMUL选择和计算顺序全部不变。依赖的是冻结XNNPACK版本；交付包需固定该头及依赖，或依既定工具流程抽取已校验一致的前端。

只把两个uint8_t改成uint32_t虽只改2行，但仍与真实头重复定义，故不作为首选。此提案不把向量改为标量、不删除优化，也不为证明方便改变行为。

## 审批后验证

先确认规范头包含与冻结环境一致、集成编译通过；再依批准补丁生成Bopt_fixed，包内冻结原版和补丁哈希。重跑本例、界限0/255及普通界限、尾部和流水多轮回归，然后用批准统一库合同与vendor规则工具证明VLEN128/256/512，最终jobs32完整门禁及搬移复检。性能尚未测，不声称无性能代价。

独立阻塞：统一库还缺vx u8m8 min/max，见 REQUEST-INTRINSIC.md。修复批准不自动解除该库缺项。
