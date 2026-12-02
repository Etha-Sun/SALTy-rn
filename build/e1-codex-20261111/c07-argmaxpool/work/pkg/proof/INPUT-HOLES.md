> 历史请求：MSG-02o 的 v1.5 已解决，当前调用与资源桥已证明。新工具阻塞见 COPY-RULE-BLOCKER.md。

# c07：v1.4 输入 stride 空隙与已知值保持的覆盖请求

MSG-02m-v14 已执行：钉住 intrinsics-v1.4/SHA256SUMS（70ebb892b9f61268f429696d252ddf98740bcf7084ea09c35b8aa90cf194ce37），include neon_array.strategies 并重新生成/编译两个策略证明。原“已定义前缀＋未定义后缀”的旧输出/索引问题已解决；四个静态调用的12项 VC_Correct 已闭合。**当前是另一个输入布局问题。**

读取未写过的输出或索引 cell，按 MSG-02m / RULINGS 第25条批准的 R47 同类建模假设处理。未定义 lane 是任意32位模式，不补零。

## L1 可达布局

固定 XNNPACK 867d5a344790802ee067be62f572c2e2722bf6fb：

- src/operators/argmax-pooling-nhwc.c:184–190 只拒绝 input_pixel_stride < channels；没有要求相等。
- :328–350 setup 只保存 input/output/index 并初始化 indirection；:343 使用 input_pixel_stride * sizeof(float)。没有初始化输入 stride 空隙。
- src/indirection.c:407、422 按像素坐标乘该 stride 填指针表。
- include/xnnpack.h:24–32 的 XNN_EXTRA_BYTES 保证额外分配，没有要求这些存储预先写值。

可取 batch=1、输入1×10、池1×10、channels=1、input_pixel_stride=2、无padding/flags=0、output pixel stride=1。K=10，也满足固定 RVV 源的 >9 断言。输入逻辑值位于 float 偏移0、2、4……18；stride 空隙1、3……可以没有写过，末尾另有正常额外分配。所有输入、输出及索引缓冲区两两分离，满足 C-018。没有做未初始化内存或可读范围的动态实验。

A_fixed 尾部源码第137–145行依次 vld1q_f32(i0)、vld1q_f32(i1)……。前两指针为 p 和 p+2。第一次四lane读取覆盖“已知x、未定义、已知y、未定义”；y 是下一池元素的 active 数据，后续必须保留。B 的 vl=1 读取只需要相应active项。

## 为什么不只是数组策略缺失

v1.4 DESIGN-w31-intr-neon.md §11 明确排除中间有洞或未定义段在已定义段之前的形状。vld1q_f32 只接收 full(base,m,L) * undef_full(base+m,u)，返回同样的两段。

- m>=3 需要把未定义的偏移1初始化，不能满足。
- m<=1 可以把偏移2的已知y忘成 undef，但合同后置不再保留y。第二次载入不能恢复原来的active值。
- undef 是独占的存储资源，不能在同一地址另 frame 一个 full(y)；那会造成重复堆资源，不能用来证明。

具体静态 fixture 在 proof/qcp-regression/input-holes（包内）：

1. float_holes.c：full1 / undef1 / full1 / undef1，实际单次载入，where m=1,u=3；QCP rc=1，不能拼出所需 undef3。
2. float_forgotten.c：用诊断 Assert 把已知y忘进 undef3，QCP rc=0，但生成的 return_wit 需要从 undef 恢复原 full(y)，未证明。这个诊断 cut 不是整核注释，也不计任何证明信用。
3. float_pair.c：相同的诊断遗忘后，第一次载入成功，第二次 p+2 载入 rc=1，缺的是 FloatArray.full(p+2,1,Y)。如果让第二次继续用 m=1,idx=2 的总窗口，它能得到任意active结果，仍不能证明原y对应的扫描结果。

MemorySnapshotGap.v 直接对 QCP CRules64.mstore_noninit / mstore 证明：undef 字节断言不能恢复原先的值；两个 Print Assumptions 均 closed。不是新增 intrinsic 合同/公理，也没有把诊断 cut 当作已证整核代码。

## 建议裁定

**推荐：共享库把 vld1q_f32 扩展为逐cell定义状态（例如 option fp32 列表或已定义掩码），返回所有已定义cell的原值资源，并对未定义lane沿用已批准的任意位模式假设。** 这样既能读 stride 空隙，也不丢失同一窗口中后续还要读取的active数据。只改调用注释/策略不能补回已丢失的值。

备选：明确授权 A 的 active-copy 尾读修复（至少九个input尾读；旧输出/index也可统一），并证明普通helper及实际函数体差分。当前没有擅自应用，也没有添加输入空隙全部初始化或 stride==channels 条件。

这不是新的数值输出反例或 XNNPACK bug 定性；是统一合同对可达内存形状的覆盖缺口。按 E1-COMMON“库缺函数/需新条件或裁定时记录并停”办理。
