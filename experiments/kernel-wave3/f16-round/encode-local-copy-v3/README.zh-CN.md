v2 真实失败目标的四条 checked cuts 分拆候选。普通 C 编码实现保持 v2，仅添加无运行行为的 Stored 标签及证明断言；固定模型、driver、原 v4 均未修改，没有 inverse helper 或公理。

断言分别验证：x!=x 的反分支不是 NaN、native encoder 的 uint32 范围、同址 `read_uint32(write_uint32(...))` 值、memcpy 返回字与 Stored 标签的原字相同。最后一条使用前标签，避免要求复制后的源内存 frame 与浮点语义一起匹配。四条断言都必须实际证明，不能仅用其假设下的最终 post 计数。

parser01 实际退出 0、58 个目标。host 入口：`python3 experiments/kernel-wave3/f16-round/encode-local-copy-v3/run.py /tmp/FRESH HOST_NAME`。WP32、30s/1024MiB、行政180s，要求58目标中仅精确两条负控 ensures 未证、无任何执行错误、所有输入 hash 不变。保留实际 SMT 导出以继续定位失败叶。

root host01 实际 56/58，36.852s；全部正义务及四条 cuts 均闭合，唯一未证为两条精确负控 timeout。全部输入 hash 不变、无执行错误、exit0、scope_accepted=true。callgraph-audit.json 以真实 Clang AST 核对三个正控仅调用已检验的 decode/encode，外部只有既有 memcpy；没有漏掉的内部被调函数。

root02 独立 fresh 复验同为56/58（37.122s），精确唯一 goal 集相同，3504个实际输入 pin 与当前源一致，记录于 root-independent-review.json。负控 timeout 仅为拒绝证据，不是模型一致性定理。

任意 nonNaN word 的 decode→encode 逆映射保持未证。这里只建立新编码接口 body 及具体控制闭包，不是原 shim 或整个 kernel 完成证明，原 kernel 净关闭仍为0。
