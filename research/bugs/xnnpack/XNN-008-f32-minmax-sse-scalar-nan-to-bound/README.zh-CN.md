# XNN-008（候选）：gemm/igemm/dwconv/vmulcaddc 的 sse 和 scalar minmax 钳位把 NaN 变成钳位上下界

> 监督者收录（2026-11-08）。发现者：W23（`build/e2e3-workers-20261106/w23-nan-clamp-siblings/work/REPORT.md` §5.2）。状态：**候选**，判断交用户（PENDING-USER P-NaN）。未对外报告。

- **实测结果**：
  - **gemm/igemm 的 sse 版**把 NaN 变成 output_max：relu6 下得到 6.0，(-1,1) 下得到 1.0。
  - **scalar 版**把 NaN 变成 output_min。
  - **dwconv 和 vmulcaddc 的 sse 和 scalar 版**把 NaN 变成 output_min。
  - **avx、fma3、avx512f 和 neon** 都传播 NaN，因为它们把常量放在第一个操作数。
- **可达性**：只要输出范围是有限的（relu、relu6、clamp），fully-connected 和 convolution 算子就会选 minmax 内核（`fully-connected-nc.c:659`、`convolution-nhwc.c:982`）。
- **注册行**：
  - gemm：`gemm-config.c` 985-986、1739（sse），698-699、1084-1085、1622、1807（scalar）；
  - dwconv：`dwconv-config.c` 318、323、169-187；
  - vmulcaddc：`vmulcaddc-config.c` 73、77、84。
- **修复**：把常量放在第一个操作数，写成 `min(vmax, max(vmin, acc))`。修复只做了提议，没有实测。
- **读码推断，未实测**：ppmm、spmm、conv-hwc2chw、dwconv2d-chw，以及 wasm-x86 风格的 `pmax`。

> **用户 2026-11-09：** 与 XNN-005 到 008 合并计为一类错误（NaN 行为跨 ISA 不一致）。有简单修复的就修复；没有的在 C-017 下证明。
