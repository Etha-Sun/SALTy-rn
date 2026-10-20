v6 唯一正 pending 是三层 write_uint32 后 read_uint32 的 out[0]==a。实际任务没有 FP 背景；三个 separation 断言被 Qed 化为 true，实际 SMT 仍含 typed shift_uint32。v7 不增加新的 helper/C 行为，只给同一 wl_store_three 加六条 checked cuts，并仅在该函数使用既有 Wp.unfold tactic 展开 typed 地址。

三条 same_address0/1/2 分别检查一次同址 read/write，frame0_after1、frame0_after2、frame1_after2 分别检查跨一次无关写入的保持。完整后置仅能在这六条实际通过后计闭合。没有新增公理、外部合同、模型或 driver；没有 clear 掉约束。

先跑18目标的小诊断：`python3 experiments/kernel-wave3/f16-round/word-lane-prototype-v7/run_body.py /tmp/FRESH body01`。它只验证 store body，须18/18、执行exit0、无错误、所有输入不变，不包含负控，不能作为模型 qualification 或端到端闭包。

通过后同源整 scope：`python3 experiments/kernel-wave3/f16-round/word-lane-prototype-v7/run.py /tmp/OTHER full01`。parser01实际181目标，须179正义务全部过、两个精确负控 ensures unknown/timeout，并满足执行/hash门控。两 runner 均固定 WP32、每 prover30s/1024MiB、行政300s，保存实际 SMT。

实际 body01 为18/18（132.792s）；full01 为179/181（146.668s），全部正义务通过，仅两条精确负控 timeout。输入不变、stdout执行错误扫描为空、实际exit0，scope_accepted=true。callgraph-audit.json 核对21函数（含全部7个 ghost helper）及29/29调用前置，无漏选内部被调函数，external只有固定 memcpy/fabsf。root 正在独立 fresh 全scope复验，尚不提前记复验通过。

store-body-audit.json 保留真实策略树：8次地址展开，5个中间 CVC5 timeout、5个中间 Z3 failed；全部地址展开后的三个 CVC5 有效 leaf 合计4.42s。132.792s耗时主要来自渐进展开之间的 solver 重试，但现有非时间戳 trace 不能做精确 wall-time归因。成功证明使用最终valid子树；不把中间失败尝试当证明，也不把stdout errors=[]说成每个solverattempt无失败。

上述三条实际执行 proofscript 已逐字复制并核对 SHA 到 evidence/store-body01-proofscripts/，linkage.json 连接六条 checked cuts 的实际 raw 记录、原脚本 SHA、持久脚本 SHA、case/model lock，避免依赖会被排除的 session 缓存。

root02 独立全scope复验同为179/181（146.413s）。root-independent-review.json 确认181 unique goal multiset（含property/function/file/line/smoke）、3520实际inputs完全相同，3500模型pins全部包含且当前实际hash一致，21函数/7ghost/29callpre闭包完整。仅接受新接口独立重放，不是原kernel准入。

v4/v5/v6 与模型均冻结保留，原 kernel C/public spec 与 original/逐字相同。三个输出的原始 word、整数 mask、native abs 浮点观察目标全部保留。任意 nonNaN word 字逆映射、mask/native 编码字精确相等、旧 shim/ISA/原 kernel 等价仍未完成。本轮原 kernel 净关闭计0。
