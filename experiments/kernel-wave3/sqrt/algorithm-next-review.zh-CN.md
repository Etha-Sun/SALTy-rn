# sqrt 算法桥的下一步审查（尚未执行）

v14 的 proof_sqrt_search_upper helper 已有完整 7/7 body/callpre/frame/termination
记录，但 scalar loop upper-preserved 与 variant 因大 sequent 下 SMT 内存耗尽
未关闭。提高总并行度不能缩短这一单 goal 的求解。完整 IEEE sqrt 后置不变。

精确 sequent 中存在同一个 native-F64 比较 B = le_f64(y*y,cast(x)) 的两个分支：
原循环更新 lo/hi，以及 ghost helper 在 !B 下给出的 x < square(decode(mid))。
候选的下一次有界诊断应先对实际匹配到的 B 使用 checked CASES cut，分别
简化两个分支和 hi/lo==mid 的整数等式，再让 Qed/小 SMT 关闭，而不是把全部
分类/codec 量词交给一次大的 native-FP query。

应以 bits_float 的实际 P_same_float(V,repr_decode32(U)) 前提定位 V，再匹配
B = le_f64(mul_f64(cast_f32_f64(V),cast_f32_f64(V)),cast_f32_f64(X))。
这样避免误匹配已经成立的 lower-square invariant；cut clause 直接复用绑定的
B，不构造未注册的底层 function term。所有 CASES children 和新增 checked cut
均应包含在最终 raw goal 审计中。官方本地 TacSplit.ml:291--299 明确支持条件
分支分解；已有 Wp.cut CASES 是等价的可检查二分。

即便 native-double 夹逼通过，仍须另证 binary32 候选平方最多48 significant
bits、相邻 midpoint 平方最多50 bits在 binary64 中精确，并把退出相邻候选、
midpoint 比较与 ties-to-even 位选择接到完整 IEEE sqrt。机器运算夹逼不替代
这些实数精确性及最终 RNE 义务。当前不声称该算法桥已完成。


一手文献还提供一个可能简化最终 RNE 分解的数学桥。Harrison 的
[Formal verification of square root algorithms](https://www.cl.cam.ac.uk/~jrh13/papers/sqrt.pdf)
§3.3（PDF 第7页）给出 HOL 形式化结论：在其浮点格式前提下，可表示非负
输入的平方根不能恰好是相邻浮点数的中点。证明用到平方根不会落入该格式
subnormal 区间，而正常中点需要 p+1 有效位，其平方需要超过 p 位。
[2024 年作者论文](https://arxiv.org/abs/2404.00387) 也专门证明同精度二进制
sqrt 的中点平局不会出现。二者是相关方法来源，不是本仓库 C 证明证据。

由此提出的候选路径是：在已经证明二分退出时确为相邻 binary32 候选、
两个平方/中点平方在 double 中精确后，再把上述无中点平局性质接到输入
binary32 的有效位约束。这或可证明当前 C 的相等分支不可达，避免直接处理
该分支的 parity 选择。但必须实际证明前提映射及桥定理，保留原分支代码，
不得把外部论文的结论直接声明为 axiom 或当作本 C 程序已证性质。
