只读 native-Z3 FP/BV 算术链诊断。不是 Frama-C body 证明，也不是原 ISA/C 反例或完成记录。case/prototype.c、runner、固定模型未改，没有新 C 候选。review.json 固定原 neon/rvv/spec、driver、Why3 浮点定义的 hash；result.json 与 fixed-scale-controls01/result.json 保存全部有限 solver 命令、实际输出与时长。

原算法只用两个 scale：0x1p+112f（word 0x77800000）与0x1p-110f（0x08800000）。完整 word→算术→uint16 halfword 参照链的不等式 UNSAT（0.124s），意味着该投影模型里未找到两条固定链的差异。该查询省去了尚需真实 C 证明的 integer/BV/memory 桥，并且固定常数规范化使两边表达式相同；不能将其计作 kernel 证明。

检查任意 inputword 对每个固定的 ±0、±inf、NaN、原两 scale 的乘法规范化，7条均 UNSAT（各<0.03s）。泛化所有 float scale 的单个大乘法规范化查询30s timeout；加法规范化查询24.07s UNSAT。后续应集中证明原两常数所需的实际 body/调用，不依赖这个未闭的泛化大目标，也不把 scale 专门化变成公开输入限制。

必须保留 raw sign 的 SAT 见证：raw=0xffc12345，经 canonical encode/decode 得word0x7fc00000。若最终NaN halfword sign从规范化字提取，输出0x7e00；从原raw提取则0xfe00。原公开 uint16 精确相等对这个差异敏感。旧/新 shim 关系仍未证明，这只是规范化模型的可审查反例。

下一候选须真实证明 scalar/vector decode→mul/add→canonical encode 的 body、规范 encoder congruence、两固定 scale 的 dup/codec 观察，并接回原 n+3 合法域和逐项 uint16 输出相等。任意word逆映射与NaN payload/sign逆关系均不作为假设。等待 v7 独立fresh后再集中生成一个算术/scale候选。
