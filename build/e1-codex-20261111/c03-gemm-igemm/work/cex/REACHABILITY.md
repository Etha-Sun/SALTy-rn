# 第二阶段 a：L1 调用域审计

审计固定 `benchmark/XNNPACK@867d5a344790802ee067be62f572c2e2722bf6fb`，文件 SHA256 与相关文件 Git 状态见 `reachability-sources.json`。这是本地源码调用域分析；本轮没有编译整个 XNNPACK operator，也不声称当前 dispatcher 在所有机器上恰好选择 E1 的原始 C 文件。E1 A/Bopt 的实测结果来自原快照，以下说明拟用于这些 kernel 的 F32 GEMM/IGEMM 调用条件。

## NaN/Inf 数据可达，不能添加 finite-only 条件

F32 FC 创建入口接收原始 float kernel/bias 指针，见 [fully-connected-nc.c:2401](/srv/home/yuechunsun/tools/lean/benchmark/XNNPACK/src/operators/fully-connected-nc.c:2401)。`f32_variant` 在 1233–1246 选择 `check_output_bounds_f32` 和 `setup_params_f32`；helper 在 1620–1639 验证 bounds、建立参数并转交原 kernel/bias。没有扫描 tensor 元素、kernel 或 bias 来拒绝 NaN/Inf。参数初始化 713–719 只转交上下界。

FC setup 将 input 直接装入 `gemm_context->gemm.a`，见同文件 3464–3478；[operator-run.c:1762](/srv/home/yuechunsun/tools/lean/benchmark/XNNPACK/src/operator-run.c:1762) 的调用在 1771–1779 直接转发 input、packed_w 和 params。权重打包 [reference/packing.cc:96](/srv/home/yuechunsun/tools/lean/benchmark/XNNPACK/src/reference/packing.cc:96) 在 110–132 复制 bias 和原权重（`copy_bias` 在 62–68 直接 std::copy_n），没有有限化处理。因此 qNaN/sNaN input、qNaN bias、权重 Inf 和相反无穷累加不被该调用链排除。

F32 convolution 创建入口见 [convolution-nhwc.c:2297](/srv/home/yuechunsun/tools/lean/benchmark/XNNPACK/src/operators/convolution-nhwc.c:2297)，直接接收 kernel/bias。`f32_variant` 在 1489–1502 把量化输入/权重 scale 检查设为 UNUSED，调用 1651–1707 的 context init；不是对 F32 tensor 逐元素做有限性检查。IGEMM 权重打包在 444–455 调用 pack_conv_goki_w，[reference/packing.cc:3334](/srv/home/yuechunsun/tools/lean/benchmark/XNNPACK/src/reference/packing.cc:3334) 在 3349–3374 按 entry/K 复制 bias/原权重，不改变 NaN/Inf。`indirection.c:56–73` 只构造指针，`operator-run.c:1824–1847` 转发表、offset、zero 和 params，不检查值。

结论：`qnan_input`、`snan_input`、`qnan_bias`、`generated_nan_0_inf`、`generated_nan_inf_cancel` 保留原版不等价为主结果。可达性依据是上述直接传递及无数据值过滤的代码路径，不是“测试没拒绝”的假定。修复标 `[VEKTO-V-候选]`，属于 P-NaN 一类；不能添加无 NaN/无 Inf 条件。

## NaN bounds 在这两条 operator 路径不可达

FC 的 [fully-connected-nc.c:533](/srv/home/yuechunsun/tools/lean/benchmark/XNNPACK/src/operators/fully-connected-nc.c:533) 在 535–547 对 NaN lower/upper 直接返回 invalid_parameter，在 549–555 拒绝 lo>hi；F32 variant 1233–1234 和 helper 1620 确保调用。Convolution 的 [convolution-nhwc.c:922](/srv/home/yuechunsun/tools/lean/benchmark/XNNPACK/src/operators/convolution-nhwc.c:922) 在 925–939 拒绝 NaN bounds，941–947 拒绝反序 bounds；F32 variant 1493 和 init 1671–1674 确保调用。

成功创建后，[microparams-init.c:590](/srv/home/yuechunsun/tools/lean/benchmark/XNNPACK/src/microparams-init.c:590) 在 595–597 原样写 min/max。Convolution 在 1147–1155 初始化该参数；FC 在 713–719 初始化。

`[VEKTO-C-候选 C-bounds]`：限定于上述成功创建的 F32 operator，bounds 非 NaN 且 lo≤hi，Inf bounds 仍允许。它忠实反映已执行的入口检查；本轮未把该条件加入任何 spec。原微内核若直接被用户调用，仍保留 NaN bounds 反例，不扩称所有调用不可达。

## zero 缓冲区内容与跳过 FMA 分别判断

F32 创建 context 的指定初始化器在 `convolution-nhwc.c:2307–2332` 没有给 `input_padding_bytes` 赋非零值，按 C aggregate 规则其值为 0。F32 variant 的 init_packing_params 为 UNUSED（1496）；全文件对该字段的赋值仅 1306/1321 的量化路径，F32 不走这些函数。[convolution-nhwc.c:816](/srv/home/yuechunsun/tools/lean/benchmark/XNNPACK/src/operators/convolution-nhwc.c:816) 在有 padding 时分配 zero_buffer，827 用该字节值 memset 全缓冲。528 计算容量包含对齐后的 K 和 XNN_EXTRA_BYTES。

`indirection.c:56–73` 的边界分支把越界空间位置指向 zero_buffer；`convolution-nhwc.c:2774–2786` 将该缓冲绑定到 IGEMM context；`operator-run.c:1834–1847` 传给 kernel。输入 offset 只应用于非 zero 指针，A 的行为与这种设计一致。

`[VEKTO-C-候选 C-zero]`：在此 F32 convolution 路径、无越权写坏内部缓冲区时，zero 指向的 K 个 float 都为正零。因此 `nonzero_zero_buffer`（zero[0]=1）的有限值反例属于原宽域微内核差异，但不属于该 operator 的 padding 状态。它不支持添加权重有限或跳过所有 zero FMA 的条件。

`zero_pointer_inf_weight` 和 `zero_pointer_nan_weight` 的 zero[0] 已经是合法 +0；权重 Inf/NaN 原样复制，padding 指针确实能出现，所以该差异仍可达。IGEMM 路径的选择见 563–579：非 vmulcaddc/dwconv 的卷积进入 IGEMM。可在一般多通道、带 padding 的卷积中，把某一 padding tap 的一个权重设为 Inf，其余权重/输入设为 0、bias=0；该 tap 中 A 的 0×Inf 产生 NaN，Bopt 跳过后保留 0。实测单 entry 单 K 见证是这个语义差异的最小 kernel 复现，不宣称已经运行完整 operator。

`[VEKTO-V-候选 V-zero-FMA]`：zero entry 仍执行顺序 FMA，且不加 a_offset；不能只修最后 clamp。修复方案本轮只记录，未改 C。

## NR 布局属于输入生成，负控不计 kernel bug

两份 E1 原 A/Bopt 都消费 NR8 panel。XNNPACK 按 gemm_config 的 nr 打包，不按随意选的 VLMAX：`convolution-nhwc.c:379–383` 取 nr；452–455 用 nr 打包，2784 的 cn_stride 也由 nr 决定。参考打包函数在 `reference/packing.cc:3348–3379` 每 bias/K plane 推进 nr。对 E1 固定 NR8 实现，调用者必须提供相应布局，不能继续沿用另一份 VLA kernel 的 NR。

`layout_vlmax_16/32/64` 故意把同一逻辑权重打包为错误 NR 并使用错误 cn_stride；A 与 Bopt 可能一致地算错，独立逻辑 oracle 必须拒绝。`layout_nr8_control` 换成正确布局后两端均符合 oracle。因此这些负控不计 A↔Bopt 反例，也不提出修复 kernel 的方案。原 harness 保留不改，新测试按正确 NR8 生成。
