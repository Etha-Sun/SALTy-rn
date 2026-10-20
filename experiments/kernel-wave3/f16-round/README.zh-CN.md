# f16 / round 本轮进度

推荐保留 `round-exact-instance/proof.patch` 作为后续合并候选。它仅在原 v04 上加两个实查 operand 断言，以及精确选择第二个 same_value 全称前提的 WP 实例策略；没有新函数、前置条件、axiom 或 assume。

- 相同 independent native32-direct Bytes 模型下，原 v04 完整 vget2 helper raw **5/7**，两条 join 断言超时；最小新候选 raw **9/9**，含两条新增 cut，且所有原目标通过。
- 全部源 global lemma 独立重放 **14/14**；完整 unit 上下文的 true 控制通过，false 与任意两个 float 同值控制均不被证明。
- 全 5609 预处理 token 一致；公开 spec 字节一致；fresh patch --fuzz=0 可重建；3418 模型文件和输入 posthash 均未变。
- **这是新独立模型下净关闭两条局部原义务，尚未整核验收。** 新模型前端 10894 源文件与原 v6 一致；share 70 个旧锁文件中 67 相同、cfloat.mlw 有明确 direct-codec delta、两份未跟踪 FloatBits32 文件缺失。不能继承原 v6 资格或改写旧 1500/1674。

`round-point-candidate` 的 Typed raw18/18 不能替代 Bytes。其新 Bytes raw16/18 把缺口转移到两条调用前件，净关闭 0；已被更小的 `round-exact-instance` 候选替代。`round-point-loop-candidate` 仍欠两条 Typed 归纳义务，只保留失败记录。

f16 的冻结 fabsf 合同确实允许负零，后续 uint16 结果可从 0x0000 变为 0x7e00；SAT 和小 C 抽象返回值 witness 在 `f16-model-witness/`。这不是实际 libc 或 kernel 反例，也不能用放宽中间 same_float 关系解决。f16 净关闭 0。

本目录没有更新正式 manifest，也没有修改冻结实现、spec、shim 或共享模型。下一步将最小 round proof 合入新独立环境候选，重跑完整 helper/caller 调用闭包和全核，再决定是否准入。
