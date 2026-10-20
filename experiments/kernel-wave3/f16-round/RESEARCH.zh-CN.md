# 本轮证明方法调查

核对基线 `1b5c4625`，只新增独立诊断和 proof 材料；不修改公共 spec、C、shim、driver 或模型。

- [Frama-C 33.0 WP 官方手册](https://frama-c.com/download/frama-c-wp-manual.pdf)，§ 2.3.9、§ 2.5：对有界整数等式使用 bitwised，把 32 位等式拆成逐位检查；shift 把逻辑位移改写为除法/乘法。实际用途：先证明 quiet-NaN 操作不改高 9 位、确实设置 quiet 位，再以除法范围关闭 NaN 分类。直接对大整数 OR 不等式调用 SMT 或 bitrange 并不稳定，历史 v05 已保留失败记录。
- 同手册 § 1.5、§ 3.8：Float 模型保留舍入，Bytes 表达复杂且仍有明确限制。不能为加速切到 Real 或无条件 pointer cast。此次不采用任何新模型。
- [Why3 官方 IEEE Float 理论](https://www.why3.org/stdlib/ieee_float.html)：浮点数值相等与对象身份须区分，正负零数值相等不能推出同符号。实际用途：解释 fabsf 冻结合同缺口，不能凭 result >= 0 和 result == +/-x 导出正零。

具体 f16 见 `f16-model-witness/analysis.json`。独立 SAT witness 只说明外部合同允许负零；真实 libc fabsf 仍返回正零，不是 kernel C 功能反例。对 f16 的 proof-only 净关闭为 0。

本轮具体反馈显示，`vget2_join` 的两条难点是全称前提实例选择。历史 `vrndne-proof-pass/v03` 的泛匹配会反复选第一个 `same_float` 前提；本轮将策略匹配精确限定为第二个 `same_value` 全称前提，并分别实例化 0 和 1。在独立 direct native32 Bytes 模型中，实际生成的两个策略脚本都选中正确前提，子目标由 Qed 关闭。源码与原 v6 相同，share 有明确 delta，故该局部结果尚不改变正式 kernel 清单。
