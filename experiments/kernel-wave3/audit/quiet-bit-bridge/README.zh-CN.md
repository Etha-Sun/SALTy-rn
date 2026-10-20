# Quiet-NaN 整数桥的小诊断

复用原 round 诊断的纯整数源，换到本轮独立 native32 前端，给右移/除法
关系采用两个不等式后件，避免盲目重复旧前端的 trivial-child 计数问题。
实际 `raw01.json` 为15/17；两个正负 NaN word 的区间后件仍未证，净关闭
原 kernel 义务记0。

`proof_quiet_exponent` 的 bitwised 策略实际检验子目标后通过；quiet-bit
设置恒等式和两个 shift/division 后件由 Qed 消掉。但消费者打印目标只保留
高位 mask 等式，没有产生足够的整数区间桥。因此没有把独立 QF_BV UNSAT、
或前面几个小引理的绿色记录当成这两个范围结论已经证明。

真实公式、命令和完整失败反馈均保留，未改任何生产 C、公开规格或模型。
