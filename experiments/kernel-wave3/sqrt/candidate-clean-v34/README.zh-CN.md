# sqrt v34 同快照依赖闭包候选

这是原普通 C 与公开 spec 不变的注释/ghost 证明候选，尚非整核准入。proof SHA256 为 `27ae448d5c3530a8bb7262fdba24bbc7131c6c217155dcc7c9740570347b9682`。独立 native32-direct 模型保持不变，不能冒称原始 v6 模型资格。

相对 v26，加入 checked 的 batch/total 强制转换归一化切分、RVV 输入点传递 helper、尾部旧值两条 cut、实际空 body 的前缀扩展 helper 及调用。最后一条 invariant 仅采用 v33 实际成功的精确点实例策略；`repr_decode32` 是 Bytes 内存读取的实际 WP 名，`fp_sqrt32` 是 driver 逻辑函数的 WP 名，不能只按打印的 Why3 链接名匹配。v33 的其他诊断 matcher 已去除。

可重建入口（在 sqrt 目录）：

```sh
python3 prepare_clean_candidate.py --name replay-v34
```

实际求解应从外层 bwrap 启动，绑定本 sqrt 目录可写，其余只读；根代理采用的其他候选 launcher 模式相同。内部命令为：

```sh
python3 run_clean_candidate.py --already-in-bwrap --build replay-v34 --name replay-v34-main --scope new-main --budget 1200 --par 64
python3 run_clean_candidate.py --already-in-bwrap --build replay-v34 --name replay-v34-helpers --scope new-helpers --budget 300 --par 16
python3 run_clean_candidate.py --already-in-bwrap --build replay-v34 --name replay-v34-globals --scope globals --budget 180 --par 8
python3 run_clean_candidate.py --already-in-bwrap --build replay-v34 --name replay-v34-controls --scope controls --budget 180 --par 8
```

单 prover 仍为 30 秒、1024 MiB。runner 对源码、proof、runtime 与模型 lock 内容列出的实际 3418 个文件逐项核验前后 hash，超行政预算终止整个子进程组。prepare 使用原 checker 恢复 assert 位置后核对原 C token、4316 Clang token 和原 spec。

本轮新 helper body 22/22、global 8/8、正反控制 4/6 合格；false 和任意两 float 相等的反控制均未证。`main-clean-v34` 实际调度 32 项，包含 v26 八项原 pending 所对应的命名目标及全部新增 cut/callpre 和 RTE，最终 29/32，451.868 秒；仅剩 `sqrt_neon_result`、`sqrt_two_prefix`、`sqrt_neon_total`。精确 review 已记录。完整整核 scope 尚未重跑；旧 v26 的 IEEE sqrt 后件仍保留，不能从局部通过数相减推出整核率。

后端明确跳过的 alignment/indirect-call RTE 与 inline statement contracts 不能当作已验证；本轮也没有独立 f32_sqrt 函数级 terminates VC。真实 loop variant 与生成的 RTE/调用前提按各 scope 检查。
