# v10通用8层关系（冻结失败）

新增有体ghost proof_dag_eight_universal，量化整数上下界的两个8层关系，实际8/8(13.376s)。完整同源scope208/209(40.215s)，仍唯一16层same_hi未证；全局9/9，控制4/6 gate=true，源码/runner/3418模型文件前后相同。实际公式已有两条全称8层关系，但16层定义展开仍令SMT耗尽资源。v11仅尝试checked unfold两侧hi16定义，无C/logic变更。未声称16关系闭包或整核准入。
