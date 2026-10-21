# v13独立参数外层instance（冻结失败）

TIP-only/depth32实际raw0/1，36.655秒。4个checked动作全部匹配并执行，最终ground等式仍进入大FP理论SMT并耗尽资源。末叶CVC5/Z3仍30秒/1GB，未省任何子目标。v14尝试显式checked Rewrite两个已经证明的点等式；原C/logic均不改。没有31候选或新kernel准入。
