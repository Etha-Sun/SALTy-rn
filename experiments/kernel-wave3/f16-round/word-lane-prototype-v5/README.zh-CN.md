隔离的新 word-lane C/shim 实现候选，原版保存于 original/，v4 及固定的3500文件 native32/fabs 模型均未修改。case/neon.c、rvv.c、spec.h 与 original/逐字相同；没有把修改 shim 的证明冒称为原版或 ISA 实现等价性。

本轮仅跑19函数的小闭包：原 raw memcpy 载入、decode、已实际56/58通过的显式赋值 encoder、整数 abs mask 三个 checked helpers 与调用、三个新的纯浮点观察 helper、原生 fabsf 包装、word→decode→fabsf→encode→uint32 store，再连接实际 byte load。新观察 helper 均有 body、全部加入 scope，调用前置也必须检查；没有依赖未证 inverse 或添加全局 lemma 假设。

流水线 out[0] 保留全部 raw 输入字（包括 NaN sign/payload），out[1] 是精确 u&0x7fffffff，out[2] 的 decode 满足 native fabs 的 sameFloat 观察。out[1] 与 out[2] 的精确字相等未被要求或声称；一般 NaN 时后者明确规范化，原字单独保存。任意非NaN word 的编码逆映射仍 open。这是边界清楚的新小接口目标，不替代原 kernel 的公开 halfword 精确相等目标。

运行：`python3 experiments/kernel-wave3/f16-round/word-lane-prototype-v5/run.py /tmp/FRESH HOST_NAME`。WP32，每 prover30s/1024MiB、行政300s，临时可写 session。parser01 exit0、154目标；真实验收须154中仅两条精确负控 ensures unknown/timeout，其余含所有 helper body、callpre、RTE、termination 全过，所有 case/model hash 不变且执行错误为空。保留全部 raw、SMT、命令及 session。

root host01 实际150/154，50.551s，输入全部不变且执行错误为空、exit0，但 scope_accepted=false。除两条预期负控外，proof_encode_observation_ensures 和 wl_abs_word_pipeline_ensures timeout。后者是 out[0]==u 跨三次 store 的整数 frame；不是 native abs 观察。未证 helper 下的绿色连接不能计接口闭包。v5 源码和 runner 冻结，后续 v6 独立。

外部 memcpy 与 IEC fabsf 仍是固定模型的外部合同/TCB，不是本轮证明其 libc body。NaN 不增加 payload/sign 反演承诺。原 kernel 净关闭计0。
