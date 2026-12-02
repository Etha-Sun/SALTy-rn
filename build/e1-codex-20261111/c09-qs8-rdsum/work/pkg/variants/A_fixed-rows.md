# [VEKTO-V-候选] A 的行计数修复

原因：原A把size_t rows转换为int，rows=2^31时在本次AArch64编译目标变为负数。固定XNNPACK的reduce shape normalization保留[2^31,16]，rows接口原样取该归约维，源码检查没有该行数上界；普通正stride=16也属于这一布局。冻结A函数体与XNNPACK NEON u16逐字相同；默认dispatch是另一u32实现，所以不宣称已执行默认operator到A的整条链。

最小语义修复：两个剩余行计数保留size_t；尾部批次数保留size_t，ceil改用商加余数非零项，避免rows+251回绕。current_batch继续保留int，使最后一次减7可以得到负数并退出。没有改通道路径、分组大小、scalar +=、zero、do-while或intrinsic。该变体尚未批准；按最新共同要求暂停用于证明，完整审阅材料见 FIX-PROPOSAL.md。建议优先回到冻结 A 的 C-005 条件证明，统一闭合 floor 语义。

普通/大行数实际回归和证明记录随REPORT更新。正式证明的条件边界仍须明确；C-005只覆盖rows<=2^24，不能以其条件证明冒称大行数修复点也已获得整核形式证明。
