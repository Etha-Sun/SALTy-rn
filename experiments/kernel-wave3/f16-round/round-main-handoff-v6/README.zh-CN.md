# round main handoff v6：冻结的局部 caller 依赖闭包

普通 C/public spec 不变，5609 tokens；单一 proof.patch SHA `e0361b5baf5d97dda40a4158af7f0aaea6a22138fb59f1df0da810d6e64b354a`。原四条 vget2 caller 前件在同一独立 native32-direct Bytes 环境 baseline1/4，本候选4/4：局部净关闭3条。不是整核验收；不修改旧1500/1674或原v6模型计数。

实际 main49/49，含全部新 assert、三条新增循环不变量的6项建立/保持，以及新sep helper调用两项前提。新增 `proof_round_tail_separation` 的完整body3/3，与原 `proof_vget2_join`9/9 一起再次完整12/12；globals14/14；controls4/6且两个未证恰为false和任意same_value负控制。3445项运行输入posthash一致。新helper以有body的纯地址范围推理重组证明，不新增axiom/assume、公开前提或实际C读写。

源/plain/proof/control/原始运行命令和raw全部持久保存。case-freeze.json固定完整snapshot、case文件及实际模型锁；plain内原float_model_lock只作历史来源，实际执行须用sqrt/model-native32-direct的lock/share/config。该独立share并非原v6精确复现。

从仓库根独立重建并行复验：

```sh
python3 experiments/kernel-wave3/f16-round/round-main-handoff-v6/replay.py /tmp/round-v6-root-fresh --workers 4 --wp-par 64
```

目标目录必须全新。runner先严格应用patch、恢复runtime assert行号、验证tokens/spec并逐byte比对已查snapshot，再在只读根、可写/tmp、禁网络的bwrap中分别跑main49、sep-body3、helper9、globals14、control6。solver保持30秒/1024MiB，每scope最多180秒。`--prepare-only`只做源与模型检查，不宣称执行证明。输出review仅为局部依赖核对，不会准入kernel、写manifest或修改case。

v1–v5诊断及未闭cuts保留，v6的frame/sep绿色不再依赖那些未证cuts。推荐冻结本候选供root独审；后续改动另建目录。
