# v3 诊断边界

v1 的 host02 是 parser failure（0 goals）；v2 实际 201/209，53.263秒，6个正目标与2个预期负控超时，输入未变。v1/v2源码与 runner 未覆盖。v3 parser02 和 gcc `-std=c11 -Wall -Wextra -Werror -c` 实际通过；完整小 scope 是否闭合取决于 host01 的 raw/result，不能继承 v2 的成功数量。

v2 的实际最终 Z3 任务已保存到 `diagnostics/exact-z3-v2/`。其中 native decode、encode、abs 映射均存在且正确选中了原生 FP 符号。non-NaN 唯一性不再是纯 QF_FPBV：uint32 采用有界 Int，decode 使用 `int2bv`，encode 使用 `bv2nat(fp.to_ieee_bv(...))`，还有 sign 与 fp.eq 的桥。abs 原实现的 mask 是 CBits 的 Int `land` 公理函数，并非 SMT `bvand`。encode 同时包含 byte map、memcpy 与编码关系。单纯把 FP 定义换名字或延长 timeout 没有消除这些连接。

v3 将 raw load 的 helper 改为 base+index（调用者不再要求自动推出 `wl_raw(p+i,0)==wl_raw(p,i)`），逻辑移位明确模拟 C uint32 截断。non-NaN 唯一性拆为 decode inverse、repr congruence 和实际 checked cuts；全部 helper body 都在 codec/all scope 检验，不以声明充当证明。encode 增加与模型已通过 control 同形的实际 byte copy/value cuts，并调用唯一性 helper。abs C 改用有界减 2^31，仍要求精确 bitmask post 和 native abs post；没有删掉原观察目标。

新增真正的 uint32 raw bytes→memcpy float input→load→reinterpret NaN sign 正控。严格 gate 只允许 `wrong_false_ensures` 与 `wrong_nan_inverse_ensures` 各1个 unknown/timeout；它们内部的前件、RTE 和终止目标均不能豁免。任何 Failed/export/IPC 错误都拒绝。

`raw-qed01` 是 none-prover 的公式生成诊断，没有产生 raw goal JSON，不能把它的退出0或空结果称为证明。`reduced-native-unique.smt2` 仅删除背景断言作 solver 诊断，实际30秒仍 timeout；未作为 Frama-C验收、未计关闭 VC。

方法资料采用原始项目来源：[Z3 bitvector theory 源码](https://github.com/Z3Prover/z3/blob/master/src/smt/theory_bv.cpp) 展示了 Int/BV 转换需额外模运算与逐位约束；[Z3 维护项目的性能问题记录](https://github.com/Z3Prover/z3/issues/1481) 也存在这类转换的性能差距。它们支持优先拆连接的方向，但不能证明当前6个目标，也不能据此添加新模型公理。当前仍使用固定 solver/model。

本轮仍是显式修改的独立 shim 原型，原 kernel C/public spec 字节不变；完整 add/mul/dup 尚未接入。NaN payload、signaling 状态和异常标志可与旧 shim 有差异，新旧 shim 等价及完整 kernel 均未建立，原 kernel 新净关闭数为0。
