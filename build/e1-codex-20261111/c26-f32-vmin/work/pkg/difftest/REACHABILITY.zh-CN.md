# L1 分析

固定 XNNPACK 来源为本仓库 benchmark/XNNPACK（配对记录为 867d5a34）。

- src/operators/binary-elementwise-nd.c:91–96 将 xnn_binary_minimum 的 fp32 路径交给 f32_vmin config。
- src/configs/binary-elementwise-config.c:825、836 选 NEON f32-vmin kernel。
- src/operators/binary-elementwise-nd.c:500–534 的 setup 仅检查 operator 状态并保存 input1/input2/output 指针，不扫描 float 数据或排除 NaN。

代码分析无法证明单侧 NaN 不可达；因此保留 A≢Bopt 主结果。原版函数接口的 batch/assert 条件也不排除 NaN。本次差分数组各有 n+padding 个有效元素，输出单独分配，未使用原地调用。

另按 E1-BATCH-NSV 第 6 节采用用户已裁定 C-017 无 NaN 条件（本 kernel 历史登记 C-002）；这不是声称真实调用路径强制满足无 NaN。当前条件证明未完成。NaN 差异不提出修复补丁。

最小新反例：n=1，a=0x7fc12345，b=0x3f800000；QEMU NEON 结果 0x7fc12345，RVV 三个 VLEN 均 0x3f800000。交换输入也复现。完整命令及原始输出见本轮 runs/originals-01/status.json（运行目录，不是封存的历史结果）。
