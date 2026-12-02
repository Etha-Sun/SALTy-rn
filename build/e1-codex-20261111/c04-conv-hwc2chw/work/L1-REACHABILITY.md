# c04：原版差异的 L1 可达性分析

分析对象为任务冻结的 A/Bopt。调用域依据为本地只读 XNNPACK
`867d5a344790802ee067be62f572c2e2722bf6fb`；7个相关文件均与 Git HEAD 逐字节一致，哈希见
[cex/reachability-sources.json](cex/reachability-sources.json)。以下是源码路径分析，**没有执行完整 XNNPACK operator**。

## 1. 从 API 到实际参数

文件路径均相对于 `benchmark/XNNPACK/`。

| 环节 | 依据和行号 | 对本轮输入的影响 |
| --- | --- | --- |
| f32创建入口 | `src/operators/convolution-nchw.c:1144-1198`，kernel/bias和几何参数写入context，再调用共同创建函数 | 没有将浮点权重、bias限制为小整数，也没有扫描它们以拒绝Inf/NaN |
| 选择HWC→CHW路径 | 同文件`:490-518` | 3×3、stride2、dilation1、四边pad1、NHWC输入、groups1进入本路径；本例input channels=3 |
| 数值参数检查 | 同文件`:649-670` | 拒绝NaN的上下界和lo>hi。本轮所有bounds均有限、lo<hi；此检查不排除NaN bias或Inf权重 |
| 选择pack和init | 同文件`:384-401`、`:773-786` | f32使用 `xnn_pack_f32_dconv_oki_w` 和对应config的minmax init |
| AArch64 config | `src/configs/conv-hwc2chw-config.c:69-73` | 使用4输出通道、2输出行的NEON FMA实现，minmax init为scalar |
| packed权重 | `src/operators/convolution-nchw.c:224-245`；`src/reference/packing.cc:4695-4741` | 每4输出通道打包，bias后依次kx/ci/ky/lane；尾通道重复最后有效通道。harness输入按这个布局构造，不依赖任意padding权重 |
| minmax init | `src/microparams-init.c:590-598` | 将output_min/max直接复制到 `params.scalar.min/max`，无额外数值策略 |
| reshape | `src/operators/convolution-nchw.c:1308-1335`、`:1404-1449` | H/W非零；输出维度为标准pad1/stride2结果；Hs=OW×4，Cs=OH×OW×4；zero buffer为零，大小3×W×4+XNN_EXTRA_BYTES |
| setup | 同文件`:1587-1592` | 直接保存调用者的input/output指针，不在input前加偏移或分配prefix |
| worker调用 | `src/operator-run.c:917-930` | y_end=start+slice，input按batch偏移，传入zero、packed weights、params及上述字节stride |
| 调度范围 | `src/operators/convolution-nchw.c:1433-1449` | 单线程slice=OH；本轮反例均start=0/end=OH，覆盖末行裁剪，不依赖不可能的start=1切片 |

可达参数的一个具体API实例：四边padding=1，kernel=3×3，subsampling=2×2，dilation=1×1，groups=1，group_input_channels=3，group_output_channels=4，input_channel_stride=3，output_channel_stride=4，flags含 `XNN_FLAG_INPUT_NHWC`（`include/xnnpack.h:66`），batch=1。finite_reorder和missing_right_inf取H=W=5，因此OH=OW=3、Hs=12字节、Cs=36字节；nan_bias取H=W=3，因此OH=OW=2、Hs=8字节、Cs=16字节。

**分发边界：** 最终优化Bopt来自SALTy的独立产物，不在该XNNPACK配置中。该版本native RVV config在`:100-104`选择的是另一个 `c3x2v` kernel和动态输出通道tile，不能直接把Bopt塞进去而保留它的打包配置。这里判定的是“本轮数据/几何属于A的调用域，Bopt作为同一4通道接口的替换实现会失败”，没有声称当前XNNPACK默认RVV后端调用了Bopt或自身出现该错误。端到端分发替换仍是后续独立任务。

## 2. 确认的差异及结论

### 有限数累加顺序

H=W=5/C=4，完整输出区间[0,3)，图像全1，zero行全0，bias全2^24。
未打包的每个输出通道仅有 `K[ky=1,kx=0,ci=0]=1` 和
`K[ky=0,kx=0,ci=1]=-2^24`，其余为0；packed位置分别为 `w[8+lane]`、`w[16+lane]`。
lo=-2^25/hi=2^25，观察(c=0,y=1,x=1)。所有权重、bias、输入都是有限binary32。

A的顺序是dx/ci/ky（A源码`:114-151`已能区分这两项），Bopt是ky/dx/ci（Bopt`:177-200`）。
结果A=`00000000`，Bopt=`3f800000`。这些数值均被API和打包器保留，没有小整数或精确和的应用前提可以排除它。

**L1：可达；保留原版不等价。** `[VEKTO-V-候选]`：Bopt保持宽度向量化，但将每个累加器的27次FMA恢复为A的dx/ci/ky顺序，允许不同累加器之间交错。不能通过改成误差容限、要求所有累加精确或只测整数来消除此反例。性能影响未测。

### NaN bias与缺失右tap

- nan_bias：H=W=3/C=4，输入全1、zero全0、权重全0、bias为qNaN `7fc00000`，bounds[-2,2]。A=`7fc00000`，Bopt=`c0000000`。检查的是NaN对有限值，不是payload差异。
- missing_right_inf：H=W=5/C=4，bias0，所有输入1/zero0，每通道仅 `K[ky=0,kx=2,ci=0]=+Inf`，即 `w[76+lane]=7f800000`，其余权重0，bounds[-2,2]。观察(c=0,y=1,x=2)：A跳过整次缺失tap计算而得 `00000000`；Bopt把数据替成0后仍执行0×Inf，经过clamp得 `c0000000`。

创建路径只禁止bounds为NaN，未禁止bias的NaN或权重的Inf。zero初始化为0正好与测试一致；奇数W和最右输出点都是正常输出。

**L1：均可达；按P-NaN记为同一NaN相关问题家族，不重复扩大payload审计。** `[VEKTO-V-候选]`：传播NaN的clamp；缺失右tap须保留accumulator并跳过该次FMA，而非零填充后继续FMA。左缺列仍须执行+0乘权重，纵向缺行仍读zero行，不能对所有padding统一跳过。仅修clamp不能使缺失右tap的语义恢复一致。所需修复指令/规则由监督者安排，本轮不实施。

### input/zero基址之前的读取

Bopt`:58-62`将每行指针回退3个float，`:147-154`做无掩码 `vlseg6`，后续merge不撤销已发生的访存。对于top1/start0，第一行的zero指针和下一行的input首行都可能触发此前置读取。

本轮分别将input或zero放在可读页首，前一页PROT_NONE，其余数据放在有前后余量的独立分配中。H=W=5/C=4、bounds[-2,2]、数据/权重/bias全0，调用区间[0,3)。A正常返回且输出全0；Bopt两种放置都SIGSEGV。后方整个可读页远大于XNNPACK要求的余量，不能将故障解释为缺少后置padding。

`include/xnnpack.h:25-32`仅承诺/要求张量数据**之后**的extra bytes（本目标16字节）。`allocator.h:59-65`返回分配基址并清零，无prefix；reshape`:1406-1423`将该基址作为zero传入；setup`:1587-1592`原样接收input。保护页对齐也满足SIMD对齐。自定义allocator可以返回这种分配，前置可读空间不属于调用者义务。

**L1：可达的访存违约；不是可接受的新增prefix前提。** `[VEKTO-V-候选]`：避免构造/读取左端无效地址，采用有效地址的masked segmented/strided load，或由规则工具支持首块单独加载再组合；必须保留原计算语义。只在harness分配更大prefix可以隔离数值反例，但不能作为修复或规格加强。

## 3. 未做的断言

没有证明任何已确认差异不可达，所以没有以 `[VEKTO-C-候选]` 排除本轮反例，也没有采用新输入条件。固定pack、zero为0、正常stride和几何均已满足，仍然失败。

int32大宽度截断只保留为未验证风险，未分配超大张量、未声称存在已执行反例。84个整数控制例未发现布局/尾通道/stride gap差异，有限测试不能证明布局正确或三种VLEN下全输入等价。

数值实验使用真实的额外前后可读分配以隔离加载违约；guard实验专门移除不被API承诺的prefix。二者证据不混用，也不把“某个allocator刚好没有崩溃”当作内存合法性证明。
