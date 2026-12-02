# c13 qu8-vadd-minmax 当前计划（MSG-03b / v1.6）

旧完整复用评估保存在 history/pre-v16/PLAN.md。A/Bopt身份、严格byte输出相等目标及三VLEN范围不变。

## 差异与本轮进展

A 是每8 byte的NEON舍入/饱和链，Bopt按shift符号和乘数相等与否分为四循环，等乘数时预加输入。Bopt先非饱和vnsra截窄再按unsigned解释，会将负值变255并截断较大正值；提前融合ozp也需修复。

已用原始init、A、Bopt、scalar-u1函数体重新复现两条乘数路径的负值反例和正值截断反例，三VLEN和两种tail策略均确认。两侧规则生成版与原版一致，NEON开启ALIASCHECK通过。非广播batch=2的L1/L2来源已核对，详细命令和范围见REPORT。

## 复用与覆盖

v1.6清单SHA256固定为 c7b58c173bf6c367f28de348731e5244a2b9bb4300f4c2efdf711357698c843f，清单全部文件通过核对。41个原版intrinsic全部覆盖，旧20项及三个候选修复依赖已补齐，REQUEST-INTRINSIC.md已标解决。

旧qu8包的ShiftFacts、ControlFacts、UnsignedModel/DecodeFacts、spec和前端修复经验用于设计参考，不继承旧合同或.vo。W22用于门禁结构参考。新数学文件直接组合统一库函数，六个数值反例引理和一个饱和代数引理已fresh编译且假设闭合；尚无C整核证明。

工具固定v1.18。NEON raw入口R31拒绝通过预处理声明入口解决；工具R21自动复制两处vext重复实参，没有aliascheck阻塞。

## 剩余依赖和执行顺序

1. **请监督者提供V-003批准规则生成入口。** 当前工具只做保持语义的lowering，没有qu8语义修复入口，不能按旧方案手改C。精确请求见REQUEST-TOOL.md。已继续完成不依赖该入口的原版复现、L1/L2、双方lowering/差分和模型事实，没有因旧库缺项整体停下。
2. 生成独立Bopt_fixed：取消提前融合ozp，恢复signed饱和截窄、signed饱和加ozp、max0和unsigned饱和。保留四循环与等乘数优化，审计copy闭包。
3. C-003忠实表达有效init参数关系（shift12..30，不是13..30），保留C-018和A可读范围，组装完整spec/bridge/witness，不排除原版合法反例。
4. 完成A/Bfix循环、尾部、三VLEN的QCP/Coq证明，以及合同逐字/变异、逐函数差分与assumptions门禁。
5. 从空目录运行完整check.py。当前入口只有部分证据，全部已实现检查通过时仍rc=3、passed=false，不能算完整交付。

整核桥接/证明初估半天到一天，低置信度；单次超过两小时的命令交监督者。当前所有命令均小于两小时；coqc外层900秒/32GiB，32workers配置，没有Coq战术级timeout。性能未测，后续交监督者统一安排。

## MSG-03c 执行更新（2026-11-12）

语义修复已按冻结原版+fuzz=0补丁生成 V-003 候选，再经批准1.18工具 lowering；不再等待语义修复入口。复查 subtract/reverse init 路径后，把两侧乘数范围扩大到±2²¹，包含合法负系数；正系数开发候选不作最终结论。128两侧完整实际C接口已在新域闭合。最终交付在只复制 pkg 的另一目录 fresh 运行完整门禁，结果与边界见 REPORT.md 和 runs/final-relocated01/status.json。

最终结果：只复制pkg后的空目录完整门禁 runs/final-relocated01 返回rc=0，798项实际C VC和174项策略字段全部关闭，墙钟2928.76秒。详见REPORT.md与DELIVERY.json。
