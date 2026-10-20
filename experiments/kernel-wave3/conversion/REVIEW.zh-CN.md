基线纠正：两个 conversion kernel 早已在 verified/manifest.json 正式收录，分别994/994和957/957。本目录使用更旧实验种子，两个v3仅是替代proof诊断，不能算新增kernel或首次准入。当前任务已转向实际待证x32-transposec。baseline-scope-audit.json复核了正式78个来源/证据hash以及本目录plain与正式plain的逐字身份。下文保留历史实验数据，不把不同候选或局部检查的数字相加。

已建立的事实：

- qu8-v1 的完整 raw 是 896/897，1398.531 秒，exit0、输入未变。唯一未闭合项为 NEON 最终 rebase 的输出前缀保持（raw 的 #line195）。这给出了实质收尾位置，但未建立整核闭包。
- qu8-v2 的 memory01 对该前缀建立、保持及新增逐点结论实际 3/3。修补保留原 ghost helper 调用，只补命名、逐点断言与 checked cut/instance 策略。v2 补丁包装错误不影响这次直接 annotated 诊断的来源，但 v2 不可准入。
- qs8-v1 selected01 实际 93/93、319.998 秒。它遗漏了一条历史 RVV centered 总断言，后续局部结果不能替代这项前提的实际检查。
- qs8-v2 center01 对遗漏断言及原 centered_mod16 引理实际 2/2、40.970 秒，输入未变。使用原证明模型的 filter 即可，无需增加 helper。其统一 selected01 已实际完成94/94、348.207秒、输入未变，另行保存。
- qu8 的最终上下文 controls03、qs8 controls02 均实际 18/20：正例通过、恰好两个故意错误的后置条件未证明。这是模型回归门，不是一致性定理。

v2 使用 Python difflib 生成补丁时，未为原来没有尾换行的 rvv.c 输出规范的 missing-newline 标记，导致严格 patch 在下一文件头拒绝。官方准备阶段拒绝属于包装错误，尚未启动证明，不能称证明失败或0/0成功。原错误日志保留在 v2/source-audit，v2 live 输入没有修改。

v3 仅用 GNU diff 重编补丁格式。provenance.json 保存了 v2/v3 每个 annotated 文件的相同 SHA256；proof.patch 的 SHA 不同，不能声称相同补丁，也不把 v2 运行当 v3 的正式全量验收。

v3 的独立审查已完成：

- source-audit/report.json：patch --batch --fuzz=0 严格重放，所有被补丁覆盖的文件与 annotated 逐字一致；普通与预处理 token 保持 qu8 12417、qs8 12252；公开 spec 字节不变。
- 同逻辑输入文件名 unit.c，用 clang14 -O0 -g0 -fno-ident 生成的 plain 与 annotated LLVM 逐字一致。该比较只说明当前编译器下的普通 C 无变化，不替代 WP 或 ISA 到 shim 对应。
- source-audit/call-closure.json：qu8 40 个、qs8 38 个 real/ghost 函数，唯一外部为 __assert_fail，无不可达定义。只是直接调用闭包，不单独建立语义正确性。
- source-audit/canonical-report.json：再次运行原 checker 的 restore_assert_locations。neon.c/rvv.c 额外增加一重 #line，字节因此与直接诊断输入不同；普通/预处理 token、公开 spec 与 LLVM 仍一致。这一差异明示保留，不称 annotated 字节相同。

模型仍是独立 model-typed-plus-v2：手头已恢复的 Typed+float 前端，唯一 WP share 差异为原 model-plus 的 Cint；math.h 使用原 model-plus 文件，Cfloat 未改。新 lock 与来源差异文件保留。没有混入 Bytes 指针规则，没有新增 axiom/assume，也没有更强的公开前提。所有新增 helper 有 ghost 函数体，统一检查仍须覆盖 helper 本体与所有调用前提。

原先计划的v3统一selected和独立全量因基线纠正而停止扩展；root保留已启动qu8替代proof诊断，qs8未启动新全量。直接诊断 runner 的 shell 返回值不是准入条件，应读 result.json.exit、raw_obligations、pending、inputs_unchanged 和正式 checker 的控制/覆盖结果。本目录的局部记录不得替换正式994/994与957/957，不计本轮新增。固定 VLEN128 的 ISA/shim 源到模型边界继续显式保留。

行政收尾：root已停止qu8-v3两个多余全量并保存administrative-stop.json，不算证明失败。旧种子v1原checker独立复验实际896/897、1512.567秒，仍只是替代proof历史实验。qs8-v3只完成official strict prepare，未启动新完整WP；已准备但未执行的runner不构成证明结果。当前实际待证研究在../transpose/，没有把conversion计为新增。
