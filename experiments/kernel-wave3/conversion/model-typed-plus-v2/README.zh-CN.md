本轮独立迁移的 Typed+float 模型，供 qu8-f32-vcvt 新诊断使用。

基础是原本机 handoff-model-front 已恢复的 IEEE share 与 Frama-C 33.0 二进制；仅覆盖原 model-plus/cint.mlw，并恢复原 model-plus/libc/math.h（全部字节原样）。wrapper 只更改安装目录、FMA driver 与 lock 路径，不添加逻辑规则。Why3 配置放在 -wp-prover 之前，避开命令行参数解析顺序问题。

没有加载 Bytes/整数 Byte codec 或旧 pointer-range 公理。math.h 的 __builtin_nanf 合同是原模型已有的 libc 信任边界；qu8 调用闭包不使用它。v1 缺这个合同导致原 correct_nan 正例未通过，原始失败保留。v2 须重新运行完整控制才能使用；控制本身不是模型一致性证明。

生成的 share 位于 .build/wp-share，不提交。model-lock.json 记录本机实际输入哈希与外部路径。证据不能因迁移路径相似而继承旧结果。
