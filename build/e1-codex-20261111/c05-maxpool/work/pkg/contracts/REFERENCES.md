# 统一合同引用

只读依赖是 `ledger.json` 的 `library.path`，当前为 intrinsics-v1.5。清单与所用文件的 SHA256 均由部分检查器核验。这里不复制或改写 intrinsic 合同。

include `neon/strategies/neon_array.strategies`，从该库策略重新生成 goal 并编译 `neon_array_strategy_proof.v`；前缀及混合单元的 VC_Correct 包含这10个策略字段。编译策略添加 `-Q <NeonLib目录> NeonLib`。读取未写过的输出或索引 cell 按 MSG-02m/02o、裁定25/26 的建模假设处理，不是已证明的 C 定义性结论。

前缀及任意混合初值问题均已解决。用 full_to_mixed_full、undef_full_to_mixed_full、mixed_full_merge_to_mixed_full 拼接，拆分后保留已知值；未新增初始化前提。新的待裁定事项是上级 `REQUEST-ADDRESS-DOMAIN.md`，不涉及库缺项。
