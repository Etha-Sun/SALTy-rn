# qu8-vadd：本轮 L1/L2 源码核对与运行边界

固定 XNNPACK：`867d5a344790802ee067be62f572c2e2722bf6fb`，本轮 `git rev-parse HEAD` 核对相同。下列路径相对于 `benchmark/XNNPACK/`；最终 ledger 钉住文件哈希。

## 参数来源

`src/tensor.c:50–81` 的 `check_zero_point` 在 quint8 分支只接受 0..255；`src/subgraph/binary.c:40–59` 将 tensor 的 scale/zero_point 直接传入 binary create。`src/operators/binary-elementwise-nd.c:162–199` 检查 scale 为有限、正、normal，add 的 `sign_b` 保持 1（`:30–35`、`:140`），随后调用所选 config 的 init。

`src/microparams-init.c:830–887` 为 qu8 scalar 参数初始化：两个 scale/output_scale 的绝对值须在 [2^-10,2^8)；由最大 scale 的 binary32 exponent 计算 shift，并明确 assert **12 <= shift <= 30**；乘数取按 shift 缩放后的 `lrintf`；bias 为 `2^(shift-1)-ma*az-mb*bz`；输出界为 0 和 255。

`[VEKTO-C-003]` 指有效调用该 init 所产生的参数关系。本包使用显式 assert 的较宽范围 12..30，不声称每个端点都可达，也不因几个示例取整数 scale 而缩小范围。这里引用 init 的前提/assert，不宣称所有任意 positive-normal scale 比例都满足该前提。直接 operator API 的 int32 zero_point 也不能无说明地套用 tensor API 的检查；以下 witness 的值本来均在 byte 范围，故不受这一区别影响。

## 参数矩形包含 subtract 和 reverse 的取值

`src/operators/binary-elementwise-nd.c:45–57` 的 quint8 subtract 设置 `sign_b=-1` 并复用 qu8-vadd config；`:196–202` 构造取负 scale 的副本，并分别以 `(a,b_signed)` 和 `(b_signed,a)` 初始化两组 params。因此只能证明正乘数不足以覆盖 C-003。本包公开合同取更宽的矩形 `-2097152<=Ma,Mb<=2097152`；input/output zero point 和输出界取 byte 范围，shift 取显式 assert 的 12..30。init 的绝对乘数 assert 在 `src/microparams-init.c:862–865`，之后按 scale 符号施加正负。保留这个矩形不加入乘数相关性；bias 字段只要求 int32，两个 kernel 都不使用其存储值，合同保持该字段。

本案数学证明的范围比 init 的实际相关集合大。调用路径分析、init 的 assert 和实际运行是参数依据；这里没有声称完成 init 的全域 Coq 正确性证明。

## 输入可读范围

`include/xnnpack.h:24–32` 明确要求调用者在 tensor 数据后额外分配 `XNN_EXTRA_BYTES`，本案两种目标为 16 byte。冻结 A 的尾部执行一次八 byte load，额外可读 7 byte 已足够。因此采用 `[VEKTO-C-候选：c13-padding]`，两个输入各持有 n+7 个可读 byte，输出持有 n 个可写 byte。来源是 XNNPACK 的公开调用约定和源代码访问宽度，没有做额外内存范围实验。C-018 则是输入、输出缓冲区两两不重叠的独立既定限制。

## 本轮实际执行

`proof/cex/replay.c` 直接调用**未改的整个 `src/microparams-init.c` 中的原函数体**；没有在 harness 中重写 init。原版反例回归保留以下四组量化参数；修复版另外覆盖八组边界/带符号系数参数：

| 组 | a(zp,scale) | b(zp,scale) | y(zp,scale) | 用途 |
| --- | --- | --- | --- | --- |
| 0 | (1,1) | (0,1) | (0,1) | 等乘数负值饱和反例 |
| 1 | (1,1) | (0,0.5) | (0,1) | 不同乘数负值饱和反例 |
| 2 | (0,255) | (0,255) | (0,1) | 正值截断反例 |
| 3 | (0,1) | (0,1) | (128,1) | 非零输出零点正对照 |

每组覆盖 15 个 batch：1,2,7,8,9,31,32,33,63,64,65,127,128,129,65536。65536 的 case 遍历全部 (a,b) byte 对；小 batch 重复主反例输入（组 2 为 a=3,b=255，其余为 a=b=0）。同时实际执行 `src/qu8-vadd/gen/qu8-vadd-minmax-scalar-u1.c` 原函数体；gold 不来自本地重写公式。修复回归共 12 组参数，增加 shift30、最大 zero point、大小乘数不对称以及负 b、负 a、双负等乘数和负的大乘数。每组同样遍历 15 个长度，包括全部 65536 个输入 byte 对；每份修复程序执行共检查 794820 个 lane。

只将 batch=2 的两个相同形状 tensor 作为非广播可达性 witness；batch=1 仅为 kernel 尾部回归。每个输入数组保留 n+7 个可读 byte；输出独立，符合 `[VEKTO-C-018]`。没有做额外内存范围实验。

## 非广播调用与 L2

`src/operators/binary-elementwise-nd.c:382–403` 将 init 参数复制到 context；两个压缩后长度同为 2 时，两侧均不为 1，选择 `op_ukernel`，不是 `opc_ukernel` 或 `ropc_ukernel`。`src/operator-run.c:1225–1235` 的 1d tile 将 count、输入、输出和同一参数交给 ukernel，不过滤输入 0 或低于零点的值。

`src/configs/binary-elementwise-config.c:1459` 起 qu8 vadd 使用同一个 scalar init。注意 AArch64 当前 config 实际选的是 NEON ld64-u32；E1 的冻结 A 函数体对应同族 ld64-u8。这里证明输入和参数在同类调用路径中可达，**没有声称本轮通过完整 operator runtime 分派执行了 test_neon**。运行证据是 init→冻结 kernel 的直接调用，operator 部分是源码路径分析。

参考语义见 `src/xnnpack/requantization.h:184–200`；本轮 gold 直接执行 scalar-u1 原实现。组 0/1 的合法负中间值应饱和为 0，Bopt 的 unsigned 解释得到 255。组 2 中正结果 65790 非饱和截窄成 254，正确结果为 255。NEON 对全部本轮 byte 对与 scalar gold 一致。

因此原版 Bopt 的差异不能用 C-003 消除，主结果仍为 BOPT-003 原版不等价；修复需独立 V-003。C-003 的合法 init 域仅用于补齐真实参数约束，不能排除这些 witness。

## 研究边界

没有完整 operator runtime 的替换分派运行，没有 init 的全域 Coq 正确性定理，没有原始 C 到 ISA 的端到端精化。`proof/cex/Chains.v` 的 6 个数值引理只在统一库函数组合层重算上述反例，另有一个通用饱和算术引理；不是 C 循环、尾部或整核等价性证明。
