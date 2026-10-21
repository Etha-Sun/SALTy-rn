v2真实depth32末叶显示：logic定义全部匹配并展开，实际native FP/codec与CBits地面位运算混合仍timeout。本版只增加两条有body的ghost常量helper及三个实际ghost调用：ar_chain(0,0x40000000)=0x40000000，ar_chain(0x7f800000,0x40000000)=0x7f800000。两helper没有requires/axiom，必须真实检验body；其纯FP策略不调用bitwised，避免再次导入位运算背景。正控再实际调用已证明常量，再展开half/emit/bias做位拼接。

四个原正控期望和三个负控合同均保留；模型/driver不改。token-delta-review.json以实际Clang预处理C词法token（去位置，不去token边界）核对普通C逐token完全相同；改动均为ghost/proof注释，旧v1/v2保留。raw sign仍直接来自原始word；公开uint16观察不降为浮点近似。

先运行真实最小28目标（两helper body+四正控）：`python3 experiments/kernel-wave3/f16-round/word-lane-arithmetic-v3/run_minimal.py /tmp/FRESH minimal01`。TIP-only、depth32、每prover30s/1024MiB、WP64、行政600s，须28/28及实际exit0、无执行错误、全部输入hash不变；此scope不包含算术C callees body，不称完整调用闭包。

最小成功后，完整249目标/32函数同源重证：`python3 experiments/kernel-wave3/f16-round/word-lane-arithmetic-v3/run.py /tmp/OTHER full01`。包括原245所有义务和新增4个helper义务；必须246正义务全过，仅3精确负控unknown/timeout，并且逐负控有真实非Qed prover记录及对应SMT exports。完整scope显式depth32，其余30s/1024MiB、WP64、行政600s不增加。

parser-all01与parser-minimal01均exit0。root真实minimal01为28/28（2.906s）；full01为246/249（170.862s），全部246正义务通过，仅原三条精确负控timeout，负控均有实际SMT尝试和非空导出，全部输入hash不变、stdout无执行错误。helper-dependency-audit.json列出全部32函数及实际22条callpre与新增4条helper义务，全部正依赖闭合。然而严格session审计发现wrong_ar_raw_nan_sign的根节点存在一个abandoned Z3 failed尝试，后续叶为timeout；现有runner仅扫描stdout漏掉此状态，因此不能声称严格负控门已过。保留真实full记录，另需无failed的负控诊断。不将v2/native-ground-review01的standalone SMT当成helper证明；未证helper不能用caller绿色掩盖。原kernel循环、n+3域到逐lane映射和原ISA/旧shim桥仍未完成，本轮原kernel净关闭计0，无manifest准入。

独立源码重建复验入口：`python3 experiments/kernel-wave3/f16-round/word-lane-arithmetic-v3/independent_replay.py /tmp/FRESH root02`。复制持久case全文件并逐SHA核对，在全新/tmp/source重新生成249目标，禁复用cache/session；与full01逐goal/property/function/file-basename/line/smoke多集比较。还需独立检查session负控failed状态，不能仅依runner的scope_accepted字段。

root02已从全新/tmp/source逐文件重建完整249：246正义务全过，仅3精确负控未证，175.260s；与full01的249 unique目标多集相同，原始及重建源码/模型输入hash全不变。root-independent-review.json审计实际32函数、22callpre和两helper4义务；四正控及mask策略JSON树已复制evidence/full01与evidence/root02，带SHA/linkage。两个完整run均保留rawsign负控一个abandoned failed，独立direct负控13/16，原SMT哈希不变；其空session不能证明所有solver尝试无failed，详见strict-negative-observation-review.json。正246闭包成立与负控观测界限分开记录。

最终per-prover诊断debug-neg02实际记录：Z3对原始rawsign根query Out of memory(6.03s)→Failed out of memory；故严格负控gate=false，不能把direct13/16的空session当所有尝试无failed。debug-option-review/actual-why3-oom-excerpt.txt保留实际摘录，原完整日志hash与result纳入审计。正246两轮Valid闭包与这个明确负控OOM界限分开。后续优先vector接口，停止重复负控。
