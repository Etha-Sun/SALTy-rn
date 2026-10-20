# f16 word-lane 最小新实现原型

这是独立的 **新 C/shim variant**，不是原 shim 的 proof-only 修复。`original/` 保留 root-native32-01 的原始 plain 文件。`case/neon.c`、`case/rvv.c`、`case/spec.h` 与该快照逐字一致；`case/shim.h` 仅把两个内部浮点 vector 的 lane 类型改为 uint32。`case-lock.json` 固定这两组文件，runner 在启动和结束核查输入 hash。

`prototype.c` 仅实现两种 raw load、四种 word reinterpret、两种 abs、共用 decode/encode、checked non-NaN 编码唯一性 helper、两种 load→reinterpret 连接及正反控制。它尚未实现完整 float add/mul/dup shim，也不编译两个完整 kernel。不得据此宣布完整候选或原 kernel 已证。

Raw load 按本已固定的 gcc_x86_64 小端 machdep 读取输入对象的 unsigned-char 字节，原始 NaN sign/payload 保存在整数 lanes。它的合同直接关联输入 byte memory，不通过会丢失 NaN sign 的 `repr32(p[j])`。reinterpret 逐 word 复制，abs 显式清 sign。decode 仅承诺 native FP 值及 non-NaN sign 关系；encode 对 NaN 显式返回 0x7fc00000，只有 non-NaN 分支才 memcpy。没有 NaN payload/sign 编码逆公理，没有新外部函数合同或未证 lemma。non-NaN 精确 roundtrip 的 helper body 和所有调用前提都在 selected scope 中实际检验。

使用已冻结共享模型 `../../f16-native32-fabs-v1`（相对于本目录的实际 runner 根据绝对路径定位），不复制或修改其 driver/source/lock。该模型带既有 IEC fabsf 外部 TCB；本原型 abs 不调用外部 fabsf，只调用其已定义的 native abs 逻辑作为 checked 观察。既有 memcpy 标准库建模、byte 模型、FP driver、C/SMT 前端和 solver 仍为显式验证 TCB。NaN payload、signaling 状态和异常标志行为可与原 libc shim 不同，新旧实现等价尚未证明。

Host 有界运行（必须使用新的 /tmp 路径和 diagnostics 名称）：

```sh
python3 experiments/kernel-wave3/f16-round/word-lane-prototype-v3/run.py \
  /tmp/f16-word-lane-host02 --name host02 --scope all --wp-par 64 --admin-timeout 600
```

也可选择 `--scope codec|words|connections|controls`。每 goal 为 30 秒/1024 MiB，WP 并行最多128，admin最多1800秒；默认600。内部 bwrap 使用只读 root、可写 /tmp、独立无网络 namespace。runner 保存真实 Frama/launcher exit、raw、全部 pending、execution errors、模型3500文件和 case 输入的前后 hash；有任何正例未过或应失败控制意外通过时脚本返回1。

`wrong_false` 与 `wrong_nan_inverse` 必须保持未证，其余 selected body、RTE、loop、termination、caller-pre 必须全过。当前 `all01` 是 namespace 权限环境失败：bwrap 在 Frama 启动前无法创建 NETLINK_ROUTE socket，0 goal，不能计为 proof failure 或 proof success。需要 host 复验后再记实际闭包。

原 kernel 新关闭 VC 计数固定为0，不修改 verified manifest、root PROGRESS 或历史整核结果。

版本 v3 的实际差异和历史运行边界见 DIAGNOSTIC-NOTES.zh-CN.md；host01 结果以其 raw/result 为准，不能沿用上面 v1 环境失败说明作为当前运行状态。
