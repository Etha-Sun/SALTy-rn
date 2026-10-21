# v9被解析器拒绝的候选

尝试在ghost函数中调用普通dag_eight_native，被Frama-C ghost:bad-use明确拒绝。exit1，没有proof raw、没有VC通过计数，不能把环境/解析失败算证明失败或成功。输入hash冻结，失败log保留。v10改为有体ghost全称关系，无ghost调用普通C。
