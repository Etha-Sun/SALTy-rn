# sqrt private comparator 实现候选 v1

这是用户新授权下的实际 C 实现重构候选，绝不是冻结原版证明。
`original/sqrt.c` 保留原始 frozen C；`source/` 是完整可读待验证程序。
唯一普通 C token 变化发生在 sqrt.c：把原本 bits_float(word) 转 double、
平方并与输入比较的表达式提取到静态 int comparator，原二分分支调用它。
其他 C/shim tokens 不变，公开 spec bytes 不变，见 source-review.json。

比较器的私有前提为 word<=0x5f800000 和非 NaN 输入；原 scalar 分类分支
之后的实际调用点必须证明这些前提。公开输入仍包括 NaN/±0/±inf/负数，
原完整 IEEE sqrt 后置保留。私有 helper body 不能只靠合同绿灯略过。

`../diagnostics/comparator-body-v1` 36/36（6.672 秒）包含实际 comparator、
proof_sqrt_search_square、proof_sqrt_search_upper 和 bits_float 的 body、
callpre、frame、termination、RTE。`comparator-search-v1` 单独检查外层
invariants/variant/callpre/RTE 的连接，最终14/16：所有调用前提、初始两界、整数范围、终止variant通过；下界/上界preserved仍因SMT压力未证，具体raw保留。

本轮仍不证明新旧完整程序等价，或 squared midpoint 在 binary64 中精确，
也不证明最终 RNE。即使机器平方夹逼通过，也只能算这个修改实现的局部
算法进展，不能报作冻结原版 kernel 通过。模型始终使用同一
model-native32-direct，未修改 driver / 添加 axioms。
