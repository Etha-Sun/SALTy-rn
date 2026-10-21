这是一份可复用的已验证 store 支持，三部分须一起迁移：

- store-strategy.acsl：checked case、地址展开与SMT叶策略。
- codec-lemmas.acsl：非NaN编码/解码同值及uint32范围；迁移后仍须实际证明两条lemma。
- loop-frames.json：循环只写已完成前缀的更精确assigns；新增保持/assigns目标必须一并证明。

来源是round-store-codec-v14，完整4store body48/48、globals16/16，两次独立fresh，原C5609token与公开合同不变。evidence-index.json保存逐文件hash和原始证据链接；当前名字保留原快照以便审计。单独拷贝策略而遗漏codec引理，在已保留实验中不能关闭这组store。

适用边界：声明的native32-direct Bytes模型，binary32、LP64/小端及当前VLEN128/RVV容量32源程序。same_float保留非NaN的符号零，NaN只要求同类；没有任意word的encode(decode(u))逆映射，也不是IEEE sqrt数值证明或ISA对应。其他kernel/profile必须重新核对真实内部函数名、调用前提、所有body/globals及控制，不能继承48/48计数。
