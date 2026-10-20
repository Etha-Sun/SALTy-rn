# 独立 fabsf 外部合同修复 v2

此模型新增需信任的 IEC 60559 `fabsf` 外部合同。**不是 libc body 证明，也不是 proof-only 关闭。** 旧模型、旧 lock、旧负零 witness、kernel C、shim 和公开 spec 均保持原样。

C11 公开草案 N1570 §F.10.4.2、C23 公开草案 N3220 §F.10.4.3 都规定 fabs 将 ±0 变为 +0、将 ±∞ 变为 +∞。该前提明确依赖符合 IEC 60559 绑定的 C/libm 实现。出处与适用边界见 sources.json。不能据此声称任意非 IEC C 实现满足该合同。

旧 math.h 仅要求 finite、result >= 0 和 result == ±x；这些数值比较不区分零号。新合同保留所有旧行为和后置条件，仅补充：result 与 fc_ieee_fabs32(x) 数值相等或双方 NaN，且非 NaN 时符号相同。

模型层只新增已定义函数 `native_abs_f32(x)=F32.abs x`，经 fabs.driver 连接 ACSL 符号；Why3 原有 SMT driver 将 Float32.abs 映射为 fp.abs。没有新增 axiom、inverse law 或未经证明的 helper。NaN 只保证类别，不承诺 sign、payload、quiet/signaling、FP flags 或 errno。

父模型选择对应 f16 原 v04 的已迁移 model-front，math.h 来自原 model-fma（SHA 29761249…e9）。未借用 qu8 的 Cint/model-plus 扩展。math.patch 与 native-abs.patch 是最小理论差异；实际 share 在 .build/wp-share，原共享目录不写入。

controls-libc.c 检查受信外部合同的推论；controls-native.c 单独检查原生 abs 映射。正反控制只是回归门，不能证明外部实现或模型一致性。所有结果使用新的冻结与独立记录，没有继承旧计数。

`diagnostics/control03/` 的 libc raw 为 57/61，四个未证目标恰好是 false、错误零号、fabs(-1)=-1、finite 输入返回 NaN 的负控制；原生 abs 为 4/4。同样零号控制在原 model-front 下为 14/17，两个正零保证未证、false 未证。`control01-parser-rejected` 保留测试公式 real/float 混用的解析失败；`control02-optional-twice-timeout` 保留额外双重 fabs 数值关系测试超时，没有将它冒记为已证明。最小控制套件没有该非必需测试。

`diagnostics/local01/` 用原 v04 patch 和 v03 的原六函数列表，实际 93/95，仍欠两个 fabs 循环同值同号不变量。原单位上下文控制为 61/65，唯一四个未证均为负控制。原派生逻辑 `L_fabsf(x)=(is_NaN(x)?x:(float)abs(x))` 位于原 proof.patch 第 21 行，原冻结 shim.h 和 spec.h 没有这个定义。生成 SMT 将其转换为 `to_fp(abs(fp.to_real(x)))`；对 infinity，fp.to_real 没有确定 IEEE 实数值。`old-bridge-infinity.smt2` 从原导出目标提取这些操作定义，Z3 返回 sat：取 to_real(+inf)=0 时派生值为 +0，而原生 abs 为 +inf。这不是实际 kernel 反例，也没有证明旧浮点/实数桥。

`f16-v04-native-abs-candidate/proof.patch` 仅把内部派生 `L_fabsf` 定义改成 `fc_ieee_fabs32(x)`，SHA 为 `443cb4aa9d24f1bbf4e8d7f7750817733d2b24b97d245384feaa61f904f9197e`。它不增加 helper、调用或前置条件；公开最终等价关系保持原样。`diagnostics/local02/` 六函数实际 **95/95**（6.637 秒），原单位上下文控制 **61/65**（四个负控制未证），14517 个预处理 C tokens 相同、spec 字节相同、10053 项模型输入及全部被冻结运行输入 posthash 均未变。

这只确认新外部合同和新内部逻辑表达下六个 helper 的闭包；**不是原模型的 proof-only 净关闭，也不是整核验收**。codec、caller、剩余 helper 和全量闭包尚未验收。当前使用 Typed+float，不是 Bytes。

`.build/wp-share` 不进入 Git；`restore-share.py` 可在该目录缺失时从固定父 share 重建，并检查原始与恢复后的 hash。恢复不覆盖已有 share。model-source-delta.json、math.patch、native-abs.patch 明确记录实际 delta；wrapper 每次执行先检查 model-lock.json。

`diagnostics/replay03/` 独立从相同 frozen 普通源重建后再次得到六函数 95/95（6.748 秒）；14517 tokens、10053 模型 pins 和全部生成输入 posthash 均一致。仍是六函数局部结果，不改变上述 TCB 与整核边界。
