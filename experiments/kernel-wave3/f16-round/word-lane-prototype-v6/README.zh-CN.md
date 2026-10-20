v5 两条真实失败目标的独立分拆候选。原版保存于 original/；v4、v5、固定模型和 driver 均未修改。case/neon.c、rvv.c、spec.h 与 original/逐字相同。

编码观察的 SMT 目标原为所有 float 上的 canonical-NaN/encoder 复合 ite。v6 用 ghost if 区分 NaN，非NaN调用新增有 body 的 proof_nonnan_encode_observation。此 helper 证明 float→encode→decode 值观察，与仍未证的任意原始 word→decode→encode 字逆映射不同；没有引用后者。

另一个失败目标原为 out[0]==u 跨三层 write_uint32。v6 把实际三次 C 写入抽成 wl_store_three，独立证明 body、输出合同及三个 checked pairwise separation cuts；pipeline 通过真实调用及 checked callpre 连接。该 C helper 抽取不增加公开目标的前置，仍覆盖全部 float/word，包括 NaN、±0、infinity；旧实现保留供比对。

流水线三个输出仍分别是原始 word、整数 mask abs word、具有 native abs decode 观察的 encoded word；没有降低目标或宣称两种 abs 字相等。所有21个相关函数（含新增 ghost/C helper）进入同一 scope。

入口：`python3 experiments/kernel-wave3/f16-round/word-lane-prototype-v6/run.py /tmp/FRESH HOST_NAME`。parser01 exit0，175目标。WP32、30s/1024MiB、行政300s，要求除两个精确负控 ensures 外全部175目标通过、实际返回exit0、无执行错误、所有 case/model hash 不变。真实 solver 结果尚待检查。

root host01 实际172/175，48.335s；编码观察与新增 nonNaN helper 均已闭合，只剩 wl_store_three_ensures（out[0]==a）这一条正义务 timeout，另两条为预期负控。全部输入不变、无执行错误、exit0，scope_accepted=false。该未证存储 body 下的 pipeline 绿色不能计完整闭包。v6 冻结，后续逐 store checked cuts 独立保存在 v7。

外部 fabsf/memcpy 仍为固定模型中的明确 TCB，非本轮 libc body 证明。原始 kernel 净关闭计0，不声称旧 shim、ISA 等价或原公开 halfword 相等已经完成。
