本轮查阅的原始资料与可执行建议：

- [Frama-C WP 官方手册](https://frama-c.com/download/frama-c-wp-manual.pdf)：用 `-wp-print` 看实际目标，再设计 `Wp.instance` 的量词实例化与 `Wp.cut` 的索引分支。策略会产生仍须证明的子目标，不能把 cut 当作假设跳过。
- [Frama-C 33 TacInstance API](https://ocaml.org/p/frama-c/33.0/doc/frama-c-wp.core/Wp/TacInstance/index.html)：本机 `-wp-tactic Wp.instance,Wp.cut` 已核对参数名，量词参数使用 `P1`。
- [Why3 1.8.2 技术文档](https://why3.org/doc/technical.html)：实例化、前提引入和策略分解可控制自动证明器的搜索。这里只用项目已有的 WP 策略入口，不改 driver 或加入未经检查的定理。

qu8 的旧完整候选将两个原 kernel 内联进 wrapper，RVV 的局部数值目标带上此前 NEON 的大量事实。候选采用已收录 f32-vlrelu 的 checked prefix/instance 方法，并尝试 `Wp.filter` 后交给现有 CVC5/Z3。它减少求解输入；所有残留子目标仍必须通过。是否有效以每次保存的 raw 为准。

环境反馈也已分离：普通沙箱中 Why3 的 Unix socket 连接报 `Operation not permitted`；使用事先批准的 bwrap 本机 IPC 检查，并保持网络隔离。另发现本机 Frama-C 33 需把 `-wp-why3-config` 放在 `-wp-prover` 之前，否则已列出的 prover 仍可能报 Unknown prover。原始失败与修正后命令分开保留。
