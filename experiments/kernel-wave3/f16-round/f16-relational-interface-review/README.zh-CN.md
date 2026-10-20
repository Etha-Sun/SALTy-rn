# f16 原始位与 native FP 接口审查

本目录只读审查 `f16-native32-fabs-v1`。没有改模型、原 shim、kernel C 或公开 spec；没有新增公理或把局部结果记为整核证明。`source-pins.json` 固定所读文件，`witness-results.json` 记录实际运行的小型 SMT 证据。round v6 完全冻结。

## 原候选缺口

生成候选 `shim.h:21–22` 只有 `logic integer L_bits32(float x);`、`logic float L_f32of(integer b);` 声明。`acsl-bits.driver:2–3` 只绑定 `repr32`、`from_repr32`，并未绑定这两个 `L_` 名称。原 `integer-f32-f16-vcvt.c:282/288–289/570/576–577` 的四个浮点 memcpy reinterpret 合同因此不能从 codec 自动得到。第五个 uint16→uint32 memcpy 没有浮点 NaN 问题，应单独判断。

将私有逻辑改为 `L_f32of(w)=from_repr32(w)`、`L_bits32(x)=repr32(x)` 可以消除未绑定符号问题，但不足以证明原全部精确 word 合同。`MemBytes.ml:413–437` 明确每次 NaN FLOAT STORE 都可选择新的任意合法 NaN word；整数 memcpy 仍精确复制实际 byte memory。`z3.drv` 对 decode 使用 native `to_fp`，对 encode 使用 `fp.to_ieee_bv`。不能由逻辑 NaN 推回原 sign/payload，也不能宣称每次 NaN store 都等于一个确定的 `repr32(x)`。

原 NEON `neon.c:56,60,64,66` 与 RVV `rvv.c:36,40,44,48,50` 都先选择 NaN 半字 0x7e00，最后仍 OR 输入 vx 的符号位。若两路浮点 materialization 分别选 0x7fc00000、0xffc00000，合法的 NaN 类别相同，半字却可为 0x7e00、0xfe00。这是模型允许行为的缩小 witness；未执行完整 kernel，也不是实际 C、libc 或硬件反例。`nan-store-sign-witness.smt2` 实际 SAT，另一条 non-NaN 等值不同编码控制实际 UNSAT。后者包含符号区分的零和无穷，不采用会合并 ±0 的 `fp.eq`。

[SMT-LIB FloatingPoint 规范](https://smt-lib.org/theories-FloatingPoint.shtml) 将每种格式的 NaN 视为单一语义元素，并不区分 signaling/quiet 或编码符号。[Why3 IEEE 库说明](https://why3.gitlabpages.inria.fr/why3/stdlib/ieee_float.html) 要求 native solver 使用公开 FP 操作，不能靠其私有公理接口补编码桥。此处直接检查了实际 driver/source，不把规范说明当作原程序证明。

## 保留原 C 的可用私有关系

用 uint32 范围内的关系 `R32(x,w)` 替代无条件精确编码：非 NaN 时 `w=repr32(x)`；NaN 时只要求 `from_repr32(w)` 是 NaN。等价的值关系还必须在非 NaN 时保留 sign，不能把 ±0 合并。

float→word 的 checked helper 可以证明 R32；word→float 可以证明 `same_float(result,from_repr32(w))`。这些关系不承诺 NaN 回编码等于 w。后续所有 callers 都须改为使用关系并实际检查。non-NaN 输入下的整个转换路线可以另外诊断，但不能增加公开 non-NaN 前提或把它当作完整公开域证明。原最终 NaN sign 的跨存储联系仍缺失，不能通过弱化内部 postcondition 隐藏。

## 首选明确修改版：word-lane shim

可在独立新目录把 `float32x4_t`、`vfloat32m8_t` 内部改为 `uint32_t lane[4/32]`。两个 kernel C 和公开 uint16 比较目标保持原样；原 shim 单独保留。这是新的 C/shim 实现与模型证明，不能冒称原 shim、ISA 桥或原 C 已证。

源文件总计需要改 13 个浮点相关定义，其余整数函数不需改：

| 接口 | 数量 | 新行为与必须检查的合同 |
| --- | ---: | --- |
| NEON/RVV float load | 2 | 输入 byte memory 直接 memcpy 至 uint32 lanes；每个 word 等于输入原始四字节；RVV inactive lanes 仍置零 |
| NEON/RVV 两向 reinterpret | 4 | word 逐 lane 复制；对所有 lane 精确相等，不经历 FP store |
| NEON/RVV abs | 2 | `u & 0x7fffffff`，包括 NaN；native abs 的 non-NaN 值关系另作 body/SMT 检查 |
| NEON/RVV multiply/add | 4 | word decode→native FP 运算→checked encode；保留原模型舍入和算式，不融合运算 |
| NEON float duplicate | 1 | scalar checked encode 后复制；实际调用只有两个有限正数常量，完整 helper 仍应定义 NaN 行为 |

共用 `decode32(uint32_t w)` 用 memcpy 读取 float，只承诺 `same_float(result,from_repr32(w))`；不承诺 NaN payload 或 sign。共用 `encode32(float x)` 先以 `x!=x` 判断 NaN，返回固定整数 0x7fc00000；只有非 NaN 分支才 memcpy 到 uint32，证明等于 repr32(x)。NaN 分支是显式 C 行为，不是新增 driver inverse law。±0/±inf 都走非 NaN 分支并保留其编码。

load 的合同应直接描述输入 byte memory，而非 `repr32(p[j])`：后者又丢失输入 NaN 原始 sign。可用四个 unsigned-char 读取组成的私有 `load_word{L}(p,j)` 定义，在本已固定的小端 machdep 上等于原始 uint32 word；或用模型已有精确 uint32 byte read。任何新增逻辑必须是定义/有 body helper，不添加无解释外部 memory-read 公理。每个 memcpy 及 caller 的 bounds、separation、frame、loop、RTE、终止都须检查。NEON full load 要保留公开 n+3 padding，RVV load 只处理实际 vl≤32。

内部转换关系改为 `L_f16_word(u)`：abs word 为 u 清 sign，bias 使用该 word；FP 阶段使用定义好的 canonical encode/decode 运算；最终 sign 始终取原始 u。两个 kernel 的输入 word 相同即可连接同一 uint16 结果，覆盖 NaN、±0、±inf 和全部有限输入，无需 NaN 双射。NaN 算术虽会规范化，但 nanmask 对所有合法 NaN word 都为真，最终 payload 仍为 0x7e00；原始 sign 来自 vx 的稳定 word。

边界：bitwise abs 与 canonical arithmetic 对 NaN payload、signaling 状态及浮点异常标志的行为可与原 libc shim 不同；公开观察目前只有最终 uint16 数组，仍需证明新两路在该观察下相等。不得由这个证明自动推出新旧 shim 等价，也不得声称已证明真实 ISA 的 NaN/异常语义。新 word abs 本身不调用外部 fabsf，因此无需继承新增 IEC fabsf 合同作为它的 body 证据。

## 与修改 kernel 的方案比较及最小下一步

另一方案是在 kernel 加旁路原始 word load，并仅在 NaN 分支输出 `0x7e00|((u>>16)&0x8000)`，非 NaN 保持原浮点路线。它也保留公开输入域和半字相等，但要改 NEON/RVV kernel 源，接口改动更分散。word-lane shim 方案让原 kernel 源保持逐字，且 reinterpret 从复杂 FP 问题变为整数复制，优先级更高。

建议先独立原型三类最小 scope：load→reinterpret 的两路 raw-word 精确闭包；decode/encode 正反控制（NaN 仅 class、non-NaN 精确含 ±0/∞）；abs/add/mul 的逐 lane body 与调用连接。NaN store 可改变 sign/payload 的负控制应保持未证。上述 scope 全过再重建全候选，不直接跑大整核。当前只有此目录两个 SMT 小检查实际完成，新增原 kernel VC 净关闭数为 0。
