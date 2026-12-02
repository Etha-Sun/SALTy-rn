# c30 输入域与证明边界

主结果是冻结原版 A/Bopt 的参数布局反例。BOPT-001 修复变体获监督者批准，仅把 Bopt 参数结构的两个 uint8_t 字段改为 uint32_t；A 不改。

条件比较的输入为正的 size_t batch、batch 个已定义的 uchar 值、随后 7 字节可读空间、足够的独立输出空间、独立参数结构。标量参数满足 0 <= lo <= hi <= 255。输入、输出和参数的分离按 C-018；lo <= hi 按 C-019。字段值范围和附加可读空间的 XNNPACK 依据见 ledger.json。

额外可读字节用 UCharArray::undef_full 表示，允许未初始化；它们不在 L 中。L 长度严格等于 batch。库 v1.7.6 提供 qcpo_vld1_u8_mixed，给出已知前缀字节和未知其余字节的关系语义，且保留同一 mixed 输入内存。其官方别名仅用于 QCP 单元，不改变原 C 函数体或原 full-load 合同。

两侧后置条件均为输出 c30_prefix(lo,hi,batch,L)，保留已定义输入、额外可读空间与参数。RVV 分别固定 VLEN=128/256/512、SEW=8、LMUL=8，并对满足库 vsl_ok 的任意 vsetvl 选择函数证明。模型和原 C 到 QCP 的对应依赖钉住的规则工具和 intrinsic 合同，不覆盖机器码、编译器正确性或任意硬件 VLEN。

spec.c 调用两侧同一份逐 token 合同，再执行 spec/compare.c 的逐字节比较。spec/witness.c 从具体局部数组构造一个合法调用；输入第一个字节为 0，参数为 [0,1]，长度为 1。witness 可以选择初始化附加字节，但一般输入合同不要求它们初始化。
