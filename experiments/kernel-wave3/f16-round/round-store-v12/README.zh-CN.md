round v10 proof-only后续：迁移sqrt的4个实际store body策略/已写前缀assigns，并为原qnan整数范围使用已有MaskBits32策略。

v11实际出现depth4/4的策略中断，本runner改depth12，其余原SMT预算不变。qnan精确公式见diagnostic-packets/round-qnan-positive-symbols01：uint32 u处于NaN区间，证明u|4194304仍在区间；不改变模型/合同。普通C5609token和公开spec应由prepare重建审计。未取得完整kernel结果。

实际结果：stores01行政240.035s耗尽，exit124，最终raw未写（0项不表示0项失败或成功）。qnan01为7/11，2个范围timeout，2个requires未尝试；exit1/Missing Test Results，不能计为正常scope通过。读取固定TacBitwised.ml确认该tactic只用于整数等式/不等式的逐位分解，不能用于本目标的整数大小比较，因此原尝试未命中适用公式。失败原始日志保留。
