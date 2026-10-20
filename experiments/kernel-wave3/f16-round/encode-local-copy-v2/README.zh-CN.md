这是隔离的新 C 实现候选，不是原 shim 或整个 kernel 的证明。固定的 f16-native32-fabs-v1 模型、driver、旧 v4 均未修改。

`float y=0.0f; y=x; memcpy(&u,&y,4)` 的显式赋值与 v1 初始化路径不同。parser01 实际退出 0、打印 54 个目标；编码 post 的实际公式包含 `write_uint32(..., is_NaN(x)?...:repr_encode32(x))`，无需从任意入口字反推编码。

root 实际 host01 得到 51/54（43.1s）：正义务 `lc_encode_ensures` timeout，另两条是预期负控。全部输入不变、无执行错误、exit0，但 scope_accepted=false。具体正控依赖尚未闭合的 encoder 合同，不能据此宣称接口闭包。失败 SMT 已保存在 diagnostics/host01/export，后续 checked cuts 候选另存 v3，v2 source/runner 冻结。

运行入口：`python3 experiments/kernel-wave3/f16-round/encode-local-copy-v2/run.py /tmp/UNIQUE_WORK HOST_NAME`。WP32、每 prover 30s/1024MiB，行政 180s；持久保存全部输入 hash、raw、命令、SMT export、session、执行错误及精确负控结果。要求 54 个目标，仅 wrong_false 与 wrong_nan_inverse 两条 ensures 为 unknown/timeout，其余 body/callpre/termination 义务全部通过。run.py 外层退出码反映该门控。

编码 NaN 显式返回 0x7fc00000，不承诺 NaN 输入 payload/sign 反演；原始输入 sign 仍应由已独立闭包的 raw-word 接口保留。两个具体正控检查 -0 与 +inf，另一个检查负号 NaN 规范化。任意 nonNaN word 的 decode→encode 逆映射仍是分离的未证目标；此实验没有假设它，也不把它计为已闭合。外部 memcpy 使用固定模型的既有合同，属于既有信任边界。
