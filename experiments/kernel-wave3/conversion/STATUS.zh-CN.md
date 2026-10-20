基线纠正：qu8-f32-vcvt 与 qs8-f32-vcvt 已在 verified/manifest.json 收录（994/994、957/957）。本目录误选更旧 integer-array-v3 种子，以下运行仅为替代 proof 的历史诊断，本轮新增整核为 0。正式记录以 verified/ 为准；当前工作已转向实际待证 x32-transposec。逐项审计见 baseline-scope-audit.json。

qu8-f32-vcvt：以下是旧种子替代 proof 的未完成实验，不代表正式包状态。

来源为 1b5c4625 的 integer-array-v3 完整候选与其已保存的 wrapper 实例化修补。旧 835/843 是历史记录；本轮不继承它的通过数，不与新局部结果相加。

新独立 Typed+plus 模型恢复原 Cint 与 libc math.h，固定 VLEN128。controls02 实际 18/20：correct_mod、correct_nan、true 全部通过，两个故意错误的后置条件均未证明。该控制是回归门，不是模型一致性证明。v1 缺 builtin_nanf 合同的失败另行保留。

selected02 实际 11/15、167.562 秒，输入未变。selected03 实际 31/34、347.85 秒，输入未变。这里检查的是旧缺口和新增 proof 依赖，不是整个调用闭包。已检查的新增标量 center helper 本体通过；原 tail2、RVV centered/converted 以及 wrapper 与 prefix 的局部目标通过。

selected03 剩余三项有具体反馈：tail1 的浮点值传递；新 converted prefix 的策略没有匹配被 Qed 改写的逐点事实；新 center helper 的调用前提缺少 C 无符号下标与 ACSL 整数下标的显式等式。selected04 修补后实际 44/44、pending 为空、315.374 秒、输入未变，所有新增 helper 本体和调用前提也包括在这 44 项里。不能把它与此前局部计数相加。

实验 v1 固定 proof.patch SHA256 为 `94605b5a96a4cd96559b6ad2af3c44e5426804da2cdcbb544c560144bc36cc8a`。普通/预处理 token 与公开 spec 均保持原样（12417 token）；调用闭包共 40 个函数，唯一外部模型是 __assert_fail，没有未纳入的函数定义。最终上下文 controls03 已完成：实际 18/20，仅两项故意错误的后置条件未证明，输入未变。完整统一 full01 已完成：实际 896/897、1398.531 秒、exit0、输入未变，唯一 pending 是 equivalent_loop_invariant_30_preserved（NEON 最终 rebase 的输出前缀不变式，原始 raw 报告 #line195）。这不是整核闭包，不能收录。root 的独立正式 checker 重放另行保留，输入及其 #line 来源差异各自记录。

普通 C、公开 spec、shim 与 driver 的源内容保持原冻结版本。新 helper 都放在单个 proof.patch 的 ghost 内，有实际函数体并生成检查目标，没有 assume、axiom 或更强公开前提。仍须完成统一全量、独立重放和正式 checker 的覆盖/冻结审查，才能收录。ISA 到 shim 的对应不在本证明范围内。


qs8-f32-vcvt：独立移植候选，不与 qu8 的计数合并。

v1 来源于同一提交的 integer-array-v3/qs8-f32-vcvt；旧 794/805 只作历史缺口清单。普通及预处理 token 保持 12252 项，公开 spec 字节不变。使用同一已控制的 Typed+plus-v2 模型；controls02 实际 18/20，正例通过、两个错误后置条件未证明、输入未变。调用闭包独立计算为 38 个函数，外部仅 __assert_fail，没有不可达定义。selected01 已完成：实际 93/93、319.998 秒、exit0、pending 为空、输入未变。仍是局部范围。

v1 selected 范围尚不含历史 RVV vhx==centered 总断言；后续逐点断言会使用它，因此局部通过也不能称完整闭包。为此冻结 v2，仅将该旧断言命名并配置 checked filter 策略，ordinary token/spec 不变，proof SHA256 为 4c59c20e5d2565d55b3c4948c7f1de290b8bc1360d6d865bce907b9689efcb22。center01 小诊断已实际通过 2/2、40.970 秒、exit0、pending 空、输入未变；原断言由 checked filter 和原 centered_mod16 引理即可证明，无需新增 helper。仍须在 v2 统一复验所有 selected 目标再做全量；不能合并 v1 的93项与 v2 的2项作为整核结果。v1 的输入保持冻结。


qu8-v2 是独立候选：仅给最终 NEON rebase 输出前缀命名，补一个 checked 逐点结论，并用 cut/instance 将前缀保持拆成旧索引与当前索引两种情况；12417 tokens/spec 保持原样。proof SHA256 为 5ad73d9ad261c831aa83e76c11fed4a4f3b0f5df5c644d2776293cc883a31a93。memory01 小检查在运行。v1 的完整896/897记录与root的正式重放均不覆盖这一新候选。

qs8-v2 selected01 后续实际完成 94/94、348.207 秒、输入未变。该统一局部结果仍不算新增 kernel，也不替代已收录的正式957/957。

行政收尾：root已停止qu8-v3两个多余全量并保存administrative-stop.json，不算证明失败。旧种子v1原checker独立复验实际896/897、1512.567秒，仍只是替代proof历史实验。qs8-v3只完成official strict prepare，未启动新完整WP；已准备但未执行的runner不构成证明结果。当前实际待证研究在../transpose/，没有把conversion计为新增。
