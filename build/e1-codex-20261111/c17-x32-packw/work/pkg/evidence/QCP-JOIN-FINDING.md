# MSG-07a：原版 A 的 for/if 前端故障可用汇合注释避开

本轮不是扩大修复批准范围，也没有使用 n=n 兼容改写。完整 A 的参数、函数体 C tokens 和完整 pw_program 后状态均保持。新汇合 Assert 是 NC2 循环 Inv 在退出位置的完整版本，额外记录 n<2；保留全部活跃 C 参数/局部变量、tuple、输入/输出资源和状态关系。开发生成器：experiments/msg07a/gen_neon_assert.py；从 runs/msg07a-neon-original-01 生成，已逐字重放至 runs/msg07a-neon-assert-replay-01。

## 对照证据

- runs/msg07a-neon-original-qcp-01：最新完整注释、去掉包外 n=n，C tokens 与原版 A 的相同 CPP 层级产物一致；189.698 秒，rc=-11，无完整 goal。不是超时。
- runs/msg07a-neon-assert-qcp-01：只增加上述 Assert，184.080 秒，rc=0，成功完成符号执行，完整 VC 接口有 228 项（101 safety、22 entail、3 return、102 partial/pure）。这不是源级 VC 已全部证明。
- runs/msg07a-control-assert-03：12 行控制流微例只改注释；两种断言各约0.317秒生成成功。runs/msg07a-control-proofs-02 为每例实现全部17项 VC_Correct 字段并 fresh 编译；Print Assumptions 仅 functional_extensionality_dep、eval_addr_expr，符合统一白名单。没有新增公理、Admitted 或战术级 timeout。微例不计父 kernel 信用。

## 失败尝试的边界

control-assert-01 缺策略目录，属于命令环境错误；control-assert-02 虽生成成功，证明暴露了 nc>0 未被注释保留，不能算闭包。control-assert-03 在 Inv/Assert 中显式保留源 Require 的 nc>0，所有微例义务闭合；未改变函数 Require/Ensure 或 C tokens。

## 对 RVV 的意义

原 RVV 故障已缩到相同 for/if 形状，故优先尝试把相应循环完整 Inv 复制为退出处 Assert，保留所有活跃量和资源；这提供不改 C 的候选方向。**本轮未把微例或 A 的成功授予 RVV 整核信用。** 旧 rejected 标量修复加 n=n 的成功生成仍只是历史诊断；新向量修复的 QCP 等 v1.6.3 及 VECPARAM/VECCALL lowering 支持到位后再做。

原版 A 继续在包外独立关闭源级义务，结果见 runs/msg07a-neon-vcs-02、msg07a-neon-returns-01、msg07a-neon-return2-02、msg07a-neon-partial-probe-01 和 msg07a-neon-partials-02。不得把其中单独编译的局部义务当成整个 VC_Correct 模块已实现。
