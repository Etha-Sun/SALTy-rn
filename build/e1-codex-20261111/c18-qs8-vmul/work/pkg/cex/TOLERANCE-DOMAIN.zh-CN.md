# ±1 候选的适用域（数值及 RDMap 列表定理已检查）

严格主规格仍保留原来的全部 binary32 scale 和 signed16 输出零点；不能把容差候选套到整个旧域。

容差候选使用 [VEKTO-C-候选]：

- `2^-16 <= scale < 2^8`（正常正 binary32），来自固定 XNNPACK `src/microparams-init.c:1060–1063` 的 product_output_scale 构造和两条 assert。
- `-128 <= output_zero_point <= 127`，对 quantized-subgraph 路径来自 `src/tensor.c:64–70` 的 qint8 check_zero_point；同文件 :332 和 :375 调用它。微核 tester 的 `y_zero_point()` 为 uint8，再减128（`test/vbinary-microkernel-tester.h:160–165`、`.cc:360–365`），独立给出相同范围。
- 输入零点和 clamp 边界继续是 signed8；不新增 clamp 顺序要求。输入只读重叠仍允许，输出与只读资源分离 [VEKTO-C-018]。

该候选针对上述参数族；不能推广成对所有直接手工构造 params、任意 signed16 输出零点或 NaN scale 的容差结论。AArch64 默认 config 选择 rndnu，而本次 E1 的 A 是冻结 fp32，dispatch 边界见 pkg/cex/L1.zh-CN.md。

`proof/coq/ModelTolerance.v` 的 `qs8_lane_tolerance` 与 `qs8_readonly_tolerance` 已检查通过，分别连接实际 binary32 运算、饱和路径和 RDMap 列表输出。中央区间由 `CentralRound.v` 处理，区间外由 `FloatEncoding.v` 和 `SaturationRound.v` 处理；不新增乘积大小或 clamp 顺序前提。当前观察关系仍标 [VEKTO-R-候选]，最终接受由监督者汇总交用户确认。
