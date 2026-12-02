# [VEKTO-C-017b]：全程无 NaN

本轮目标是冻结原版 A 与原版 Bopt 的条件等价，kernel 不作语义修改。

spec.c::equivalent 与 test_rvv 的前置条件包含 c017b(kc,zp,A,Ps,inv,lo,hi)。其定义在 proof/coq/NoNanTrace.v：c017b_check=true。布尔检查器枚举全部 packed panels 和每个 panel 的16个 lane，检查 inv_scale、上下界、scale、bias，以及整数转浮点、乘 inv_scale、FMA 三步的结果均非 NaN。该条件是输入上的可计算谓词，不比较 A/B 的输出，也不要求它们先验相等。允许 Inf，只排除 NaN 和会产生 NaN 的计算；仅要求所有输入有限并不足够（见保留的 finite-domain 反例）。对 padding lane 同样作检查，覆盖原 NEON 实际运算的整个16列向量。

NEON 的单边公开合同保持更强的无数值限制版本，其既有证明对整个 binary32 域成立。RVV 在 C-017b 下实现同一参考输出；caller 在 C-017b 下调用两边。参考模型保留前任的 fixed_clamp 名称，它只是数学上的 NaN 传播参考函数，没有用到已撤销的 Bopt_fixed 源码或补丁。c017b_clamp 证明此数学函数在条件域内等于原 RVV 的 vfmax/vfmin 组合。

原内存/形状前提继续保留：mr=1、nc/kc>0、NR16 packed layout、A的8字节向上取整可读范围、64位地址容量、C-018输入输出分离。已批准的 cn_stride 条件是nc>16时stride%4=0；不增加stride>=64，允许完整float单元的输出重叠，参考模型保留顺序写入的最后值。

XNNPACK fully-connected-nc.c:533的检查拒绝NaN上下界和lo>hi，:1095注册qc4w variant、:1620调用检查。当前C-017b形式不额外收窄到lo<=hi：全程非NaN时两侧即便界限逆序也可一致；有序界限是调用路径上可引用的更强事实。C-017b是用户在MSG-08a中明确批准的数值条件，不声称XNNPACK自动保证每个中间值非NaN。

原版无条件不等价及仅输入非NaN时的不等价仍是主结果之一。原NaN、Inf*0和有限输入溢出反例保留用于门禁回归；它们不满足C-017b。
