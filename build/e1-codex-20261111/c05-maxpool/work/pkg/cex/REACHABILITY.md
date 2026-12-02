# 原版反例的 L1 调用域审计

2026-11-11，固定 XNNPACK `867d5a344790802ee067be62f572c2e2722bf6fb`。本文件区分本轮实际执行的 kernel 反例与源码级调用链审计；没有声称已经编译运行整个 XNNPACK operator。证据源码及摘录哈希见 `reachability-sources.json`。

## 调用路径与内存

源码路径均相对于仓库根：

| 路径/行号 | 事实与作用 |
| --- | --- |
| `src/subgraph/max-pooling-2d.c:59–74`（位于 `benchmark/XNNPACK/`） | fp32 node 进入 `xnn_create_max_pooling2d_nhwc_f32`，传 pooling 形状与 output_min/max。 |
| `src/operators/max-pooling-nhwc.c:252–270` | create 拒绝 NaN lo、NaN hi、lo>hi；不扫描输入 tensor。 |
| `src/configs/maxpool-config.c:83–85` | AArch64 选择 NEON u4 和 `xnn_init_f32_minmax_scalar_params`。Bopt 是 E1 替换候选，不是声称该 config 已选用的上游实现。 |
| `src/microparams-init.c:590–597` | init 仅复制 min/max，不能把输入中的 NaN 消除。params 布局为 `src/xnnpack/microparams.h:97–102`，与 A 注释/Bopt 原结构一致。 |
| `src/operators/max-pooling-nhwc.c:69–75,392–423` | pooling_size 不能为零；输入尺寸、channels 为正，输入/输出 pixel stride 至少 channels。 |
| `src/operators/max-pooling-nhwc.c:474–540` | reshape 建 indirection，传 pooling_size/channels、input_increment、output_increment 和 params。 |
| `src/indirection.c:413–423` | 无 dilation 时，根据空间坐标与 input_pixel_stride 生成指针，不检查或转换 float 数据；border 复用实际输入地址。 |
| `src/subgraph/max-pooling-2d.c:238–256` | setup 把实际 input/output 数据指针向下传递，仅检查非空。 |
| `src/operators/max-pooling-nhwc.c:647–680` | setup 检查类型与运行状态，记录 input_offset/output；没有对数据 NaN 或 input/output 重叠的显式拒绝。 |
| `src/operator-run.c:1008–1022` | task 原样转发 pointer table、input_offset、pooling_size、channels、bounds，kernel 参数 input_pixel_stride 固定传 0；不扫描输入。 |
| `include/xnnpack.h:24–32` | NEON/RVV 所在的非 Hexagon 分支要求 tensor 末尾至少 16 可读额外字节。用例每行都有至少四个额外 float；A 尾读四个 float 有存活对象支持。 |

**一条具体可达的 NaN 形状：** batch=1、H=1、W=2、C=1，pool=1×2，stride/dilation 都为 1，无 padding，input_pixel_stride=8 floats，output_pixel_stride=1，lo=-Inf、hi=+Inf。输入两行第一个 float 分别是 `7fc12345` 和 `3f800000`，padding 仍为有效 float 对象，输出独立。reshape 的输出为一个像素，indirection 是这两行，input_pixel_stride 的 kernel 参数为 0，与 `nan_first` 用例吻合。

创建/reshape/setup/compute 路径没有将任意输入 float 限制为非 NaN，输入也不是只来自某个保证无 NaN 的 producer。因此 `nan_first` 等输入数据 NaN 差异不能认定为不可达，不能用调用路径证明 C-017。此结论是上述源码路径的审计推断，实际原版 C/QEMU 反例已独立执行。

## 逐类结论与候选条件

| 用例 | L1 结论 | 处理 |
| --- | --- | --- |
| `nan_first`、`nan_second`、`snan_first` | 正常几何/独立缓冲区可达，输入数据不被验证成非 NaN。 | 原 A≢Bopt 为主结果；按 P-NaN 计同一类问题。 |
| `nan_tree9`、`nan_all`、`nan_late_pass` | 同样可达；分别可构造 1×9、1×2、1×10 pooling。 | 保留树优先级/全 NaN/后续 pass 证据，归入同一 NaN 类。 |
| `nan_tail_c{1,2,3,4,5,31,32,33,63,64,65,127,128,129}` | 用 pool=1×2，input pixel stride 至少 C 加 padding，均可满足 caller 尺寸约束。 | 最后一个 channel 的 NaN 不能作为尾部无效数据排除。 |
| `nan_lower_bound`、`nan_upper_bound`、`nan_both_bounds` | direct kernel 可调用；该固定 f32 operator 的 create 明确拒绝，所以不能由其 init 路径到达。 | `[VEKTO-C-候选] !isnan(lo) && !isnan(hi)`，只对该 operator 来源适用，不能冒充任意 direct kernel 的原前提。 |
| `zero_kernel_extension` | 本轮两侧相等；create 拒绝 pooling_size=0。 | `[VEKTO-C-候选] K>0` 有 operator 路径依据；不删除原 kernel K=0 的扩展测试，不把它作为原始全域等价的证明。 |
| `reversed_bounds_extension` | 本轮两侧相等；create 拒绝 lo>hi。 | `[VEKTO-C-候选] lo<=hi` 对该 operator 有依据。 |
| 两个 `alias_*` | 真实 C 执行的纯有限数差异；params 与数据独立，源码没有输入/输出 restrict，harness 没有无效地址或类型双关。直接 setup 路径没有显式重叠拒绝，不能据现有证据宣称不可达。 | 原样保留；支持域是否承诺这种 in-place/部分重叠行为仍需监督者裁定。**未加入 disjoint 条件。** |

上述候选条件没有写入 spec 或用于证明。caller 的 kernel `input_pixel_stride=0` 是本路径特性；回归中的非零值用于检查源码更一般的接口，不能声称它们均由该 operator 产生。

## 有限数重叠反例的具体构造及边界

- `alias_late_tap`：P=1、K=10、C=1，前九行值为 1，第十行为 100，lo/hi=±Inf，output 指向第十行。A 的首 pass 把 1 写回第十行，之后重读该行，最终为 1；Bopt 在唯一 store 前已读出 100，最终为 100。可用 H=1、W=10、pool=1×10、input pixel stride=8 对应 indirection，setup 输出指向 input 第十行。
- `alias_shift_channel`：P=1、K=1、C=5，输入 `[1,2,3,4,5]`，output=input+1 float。A 先处理四通道，覆盖 input[4] 后尾读，结果 `[1,2,3,4,4]`；Bopt 一次读取五通道，结果 `[1,2,3,4,5]`。pool=1×1、C=5、input pixel stride=12 可构造该内存几何。

不能仅因 setup 没有运行时检查就断言 XNNPACK 公开承诺重叠语义；也不能仅因常见使用独立输出就认定反例不可能。`src/runtime.c:387–403` 的自动原地复用白名单没有 maxpool，这只能排除该优化路径自动制造复用，不能排除 direct setup 或外部缓冲区。旧 maxpool spec 的输入/输出分离资源也只是旧规格的边界，不能代替 L1 依据。此支持域问题保留给监督者；NaN 主反例完全不依赖它。

## 只提出方案，不实施的修复/条件结果

- `[VEKTO-V-候选]` **精确 NaN 修复**：按 A 的九输入树、重复 fallback、分组/previous-pass 顺序复现传播，每个 max/min 额外恢复 signaling 优先于 quiet、保留 payload/sign/quieting。可复用旧包的四阶段恢复和树模型，但须改用统一库并审计所有 helper。当前 Bopt 的两实参交换不能改变 RVV maximumNumber 的 NaN 抑制，单改 clamp 也不能恢复早已丢失的输入 NaN，因此本例没有“交换一个操作数”式的简单修复。不实施旧大补丁。
- **P-NaN / C-017 方案**：依据用户 P-NaN 通知，可提出后续无 NaN 输入的条件结果；必须明写它比原规格窄，且条件来自用户政策，不是本调用链证明不可达。bounds 的 non-NaN/ordered 条件有 create 依据；别名支持域和 A 大 K 计数尚需分别解决，不能因 C-017 自动声称所有有限数都等价。
- `[VEKTO-V-候选]` **保留重叠源行为**：若监督者确认重叠属于目标域，需在重叠路径保留 A 的九项分组、四通道 store/重读顺序，或另立源修复变体；对独立缓冲区保留 Bopt 快路径。这样的分派/访存顺序修复及其性能成本须单独审阅，当前没有实施或性能结论。

本轮没有证明、没有缩域，也没有宣称修复版已存在。A 的大 K 截断/溢出仍是待审计问题，本轮没有用大型指针表执行它，更未将 UB 算成已定义输出的差异。
