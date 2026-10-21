v1 保留的四条正控失败目标补证候选。只增加一个 proof-strategy 注释块，删除该块即与 v1 arithmetic.c 逐字相同；native gcc 预处理后的普通 C 字节/hash也完全同，delta-review.json 可核对。所有合同、四正控/三负控、模型/driver不变。原四个期望值已由 v1/native-replay01 真实运行原kernel与候选在O0/O2核对，故本轮没有硬改期望或删除正控。

v1失败SMT留下抽象的 L_ar_half/emit/bias/chain 等具体逻辑定义中的 ground bitmask/shift。新策略只展开这些既有定义并调用既有 Wp.bitwised32，所有生成子目标都须真实通过，不引入假设。v1 的205非control义务、22callpre与完整summary依赖审计见 ../word-lane-arithmetic-v1/point-closure-audit.json；本候选完整scope仍须重证，不能仅借旧计数。

先诊断40目标：`python3 experiments/kernel-wave3/f16-round/word-lane-arithmetic-v2/run_controls.py /tmp/FRESH controls01`。要求四正控全部通过、仅三条精确负控 unknown/timeout（37/40），无执行错误/实际exit0/输入hash不变。controls-only 未选择callee body，不能据此宣称调用闭包。

通过后完整重证：`python3 experiments/kernel-wave3/f16-round/word-lane-arithmetic-v2/run.py /tmp/OTHER full01`，245目标/30函数，必须242正全过，仅3精确负控未证。两runner WP64、30s/1024MiB、行政600s，保存SMT/session/raw与实际退出。当前只有parser-all01/parser-controls01通过，还没有实际solver结果。

另备 runner-only 诊断 `run_split_controls.py /tmp/FRESH split01`，不修改上述运行中的 source/runner/case-lock。positive只选四正控，24个精确白名单目标，默认prover仅TIP，最终ArPointLeaf仍显式调用Z3/CVC5；因此不在每次partial unfold之间重复默认SMT。negative另用原Z3/CVC5 profile真实尝试三条负控，16个精确白名单目标，必须13内部正义务全过、仅精确3条ensures unknown/timeout；逐条要求实际非Qed prover记录和对应非空SMT export，不接受仅未尝试的unknown。negative任何session failed attempt也拒绝。split-controls-whitelist.json只提供目标白名单，不继承任何证明状态。新runner与白名单自身加入实际pre/post hash记录，既有case-lock不动。整个split诊断也不计调用闭包，最终仍须245完整scope。

实际 controls01 34/40（306.295s、exit0、输入不变、无stdout执行错误），NaN正控闭合，三条非NaN正控与三条负控未证。split01 positive21/24（2.398s），三条正pending都是unknown、仅Qed、恰好5tactics；negative13/16（32.568s）具有真实SMT记录与exports，负控gate通过而总gate=false。证据与4条实际策略树已复制evidence/depth5-split01/并核对hash。固定前端 wp_parameters.ml 默认AutoDepth5；register.ml传给ProverScript，ProverScript.ml326使命名策略也在此限深硬停。

新增 runner-only `run_split_depth32.py /tmp/FRESH split-depth32-01` 仅给positive加有限-wp-auto-depth32，negative仍原SMT profile，其余精确白名单/实际负控尝试/输入hash门控不变，旧runner不改。源码及模型无需改变；depth32尚待真实结果。此诊断成功后完整245scope亦需明确相同深度预算重证，不能再用默认depth5并宣称已经复验。

depth32实际仍positive21/24（35.258s），三条正pending均11tactics到达bitwised末叶，故排除了限深和L_ar_*匹配问题；negative13/16（32.426s）门控过，总门控false。Z3末叶已有真实native mul/add/to_ieee_bv，CVC5 encoder仍是固定模型的保守UF；失败是ground FP/codec与CBits bit_test/land/lsr混合。native-ground-review01 将完全相同FP/codec常量表达式单列且无CBits背景，两个反等式分别UNSAT0.091/0.063s；这仍非WP body证明。后续v3以两条实际checked helper body隔离这两个常量关系，旧记录/模型/source不改，未再增加深度或时间预算。

原uint16逐lane/point精确相等仍为小程序目标，原kernel循环/n+3域连接及旧shim/ISA等价没有完成。本轮原kernel净关闭计0，无准入/manifest修改。
