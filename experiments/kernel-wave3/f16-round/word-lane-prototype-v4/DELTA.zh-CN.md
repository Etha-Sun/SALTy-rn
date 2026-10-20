# v4 raw load 接口候选

原 v3 全部输入/runner 保留，本目录仅尝试 raw-memory 接口重组；它不声称关闭 non-NaN inverse，也不把缺失的 FP 桥隐藏到新模型。

`wl_raw{L}(p,j)` 改为模型中已有的 uint32 byte view `((uint32_t*)p)[j]`。这发生在 ACSL 逻辑观察中；实际 C 不通过 uint32 指针 dereference float 对象，而用 `memcpy(&u,p+j,sizeof u)`。checked `raw_copied` 断言、有效性、frame、所有调用前提、循环与终止都必须通过。这样仍直接观察输入 memory 的完整原始 word，NaN sign/payload 不经 native float 值重建。

旧逐字节 `wl_raw` 的移位/OR 桥仍保存在 v1/v2/v3 的精确源与失败公式，不作为新 uint32-memory 接口或公开结果的额外前提。公开 `neon.c`、`rvv.c`、`spec.h` 与 original 副本逐字保持，模型3500文件保持固定。raw load 的 uint32 字节解释依赖已固定的 Bytes model/machdep，未增加任何 alias driver 规则、公理或 C alias 读取。

新增 `--scope raw` 检查 raw-load helper、两个 vector load、四个 reinterpret、两路连接、两条 raw NaN 正控和 false 负控。该 scope 不包含 abs/FP arithmetic/codec/inverse，因此即使全部绿色也只能记 raw-memory 接口局部闭包；不能称完整 interface/kernel。严格负控只允许 `wrong_false_ensures` 单条 unknown/timeout。

```sh
python3 experiments/kernel-wave3/f16-round/word-lane-prototype-v4/run.py \
  /tmp/f16-word-lane-host-v4-raw --name raw01 --scope raw --wp-par 64 --admin-timeout 600
```

当前 parser01 实际 exit0。host `diagnostics/host-raw01` 实际136/137，41.797秒：全部136个正义务通过，唯一 pending 为预期 `wrong_false_ensures` timeout；scope accepted=true，3500模型与case输入前后hash全部相同、execution errors为空。这是 raw-memory 接口的真实局部闭包，包含两个 load body、四个 reinterpret body、两种连接及 NaN raw-byte-load 符号正控，且不调用 abs/decode/encode/inverse。root 的独立 fresh replay/callgraph 审计另记，不把本次候选 runner 运行当作独审。

本目录 case/runner 自 host raw01 后冻结。v3 的 inverse-only 纯逻辑诊断仍1/2（inverse open），与这里独立；必须先实际关闭 inverse body/lemma 后才能称 non-NaN codec 闭包。完整 float arithmetic/dup 尚未接入，完整 kernel、新旧 shim 等价与 ISA 桥均未建立。原 kernel 新净关闭数仍为0。
